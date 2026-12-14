import ChoiceMaps

/-! Substitute a whole expression depending on a new input at
every use of the original one. Free rigid names in either
expression keep their levels. -/
namespace Matching.Choice

variable {A B a b : Ty} {Γ Δ : Ctx}

def left (Δ : Ctx) : {Γ : Ctx} → Ren Γ (Γ ++ Δ)
  | _, _, .vz => .vz
  | _, _, .vs i => .vs (left Δ i)

def right : (Γ : Ctx) → Ren Δ (Γ ++ Δ)
  | [], _, i => i
  | _ :: Γ, _, i => .vs (right Γ i)

def join : {Γ : Ctx} → Frame B Γ → Frame B Δ → Frame B (Γ ++ Δ)
  | [], _, d => d
  | _ :: _, e, d => fun x => match x with
    | .vz => e .vz
    | .vs i => join (fun j => e (.vs j)) d i

theorem join_left (e : Frame B Γ) (d : Frame B Δ) (j : Var Γ a) :
    join e d (left Δ j) = e j := by
  induction j with
  | vz => rfl
  | vs j ih => exact ih (fun k => e (.vs k))

theorem join_right (e : Frame B Γ) (d : Frame B Δ) (j : Var Δ a) :
    join e d (right Γ j) = d j := by
  induction Γ with
  | nil => rfl
  | cons _ Γ ih => exact ih (fun k => e (.vs k))

structure Map (B A : Ty) where
  {ctx : Ctx}
  env : Frame B ctx
  term : Tm ctx A

def Map.act (p : Map B A) (v : Obj B) := eval rigid (data p.env v) p.term

def hide : {a : Ty} → Source A a → Source B a
  | _, .ask => .name (fun _ => .con 0)
  | _, .name s => .name s

def put (p : Map B A) (j : Var Γ a) : Source A a → Tm (Γ ++ p.ctx) a
  | .ask => ren (right Γ) p.term
  | .name _ => .var (left p.ctx j)

def lift (p : Map B A) (e : Frame A Γ) : Frame B (Γ ++ p.ctx) :=
  join (fun j => hide (e j)) p.env

def plug (p : Map B A) (e : Frame A Γ) : Sub Γ (Γ ++ p.ctx) := fun j => put p j (e j)

theorem put_eval (p : Map B A) (e : Frame A Γ) (j : Var Γ a) (v : Obj B) :
    eval rigid (data (lift p e) v) (plug p e j) = data e (p.act v) j := by
  simp only [plug,data,lift]
  cases h : e j with
  | ask => simp only [put,eval_ren,data,join_right,val]; rfl
  | name s => simp only [put,eval,data,join_left,h,hide,val]

def Row.change (r : Row A) (p : Map B A) : Row B :=
  ⟨lift p r.env,sub (plug p r.env) r.term,r.level⟩

theorem Row.after (r : Row A) (p : Map B A) (x : Obj B) :
    (r.change p).read x = r.read (p.act x) := by
  simp only [change,read,observe,eval_sub,put_eval]

end Matching.Choice
