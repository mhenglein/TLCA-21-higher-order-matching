import AdvArenaBridgePlans

/-! Semantic preservation for the name translations. -/
namespace Matching.Adversary.Arena

open Colours (Hue)
open Matching.Adversary.Queue

theorem queue_next_put {α : Type} {m : Nat} (r : Representation α (m + 5))
    (g : Queue.Game α) (s : α) (b : Bool) (t : Slot m) :
    (queueGame r g).next (.put b) (stateCode r s) t =
      some (fun d => (hueCode m (g.put s b d).1, stateCode r (g.put s b d).2)) := by
  simp [queueGame,decodeState_code]

theorem queue_next_get {α : Type} {m : Nat} (r : Representation α (m + 5))
    (g : Queue.Game α) (s : α) (i : Hue) :
    (queueGame r g).next .get (stateCode r s) (hueCode m i) =
      some (fun _ => (ghostSlot m, stateCode r (g.get s i))) := by
  simp [queueGame,decodeState_code,decodeHue_code]

theorem plays_compile {α : Type} {m n k l : Nat} (r : Representation α (m + 5))
    (g : Queue.Game α) (fr : FwdRef n k l) (u : Env (Slot m) n)
    (s : Fin k → α) (p : Fin l → Hue) (w : Plan n)
    (rel : FwdRelated r fr u s p)
    (h : plays (queueGame r g) w u) :
    ∃ q, compile fr w = some q ∧ Queue.satisfies g q s p := by
  induction w generalizing k l with
  | stop x =>
      cases e : fr.state x with
      | none =>
          cases f : fr.label x with
          | none =>
              have bad : (queueGame r g).accept (u x) = false := by
                rw [rel x]
                simp [queueGame,fwdValue,e,f,decodeState_ghost]
              change (queueGame r g).accept (u x) = true at h
              rw [bad] at h
              cases h
          | some j =>
              have bad : (queueGame r g).accept (u x) = false := by
                rw [rel x]
                simp [queueGame,fwdValue,e,f,decodeState_hue]
              change (queueGame r g).accept (u x) = true at h
              rw [bad] at h
              cases h
      | some i =>
          refine ⟨.stop i,?_,?_⟩
          · simp [compile,e]
          · change (queueGame r g).accept (u x) = true at h
            rw [rel x] at h
            simp [queueGame,fwdValue,e,decodeState_code] at h
            exact h
  | step a x y w ih =>
      cases a with
      | put b =>
          rcases h with ⟨f,hf,hs⟩
          cases e : fr.state x with
          | none =>
              cases q : fr.label x with
              | none =>
                  have bad : (queueGame r g).next (.put b) (u x) (u y) = none := by
                    rw [rel x,rel y]
                    simp [queueGame,fwdValue,e,q,decodeState_ghost]
                  rw [bad] at hf
                  cases hf
              | some z =>
                  have bad : (queueGame r g).next (.put b) (u x) (u y) = none := by
                    rw [rel x,rel y]
                    simp [queueGame,fwdValue,e,q,decodeState_hue]
                  rw [bad] at hf
                  cases hf
          | some i =>
              have hf' : f = fun d =>
                  (hueCode m (g.put (s i) b d).1, stateCode r (g.put (s i) b d).2) := by
                have z := hf
                rw [rel x] at z
                simp [fwdValue,e,queue_next_put] at z
                exact z.symm
              subst f
              obtain ⟨q,hq,hqplay⟩ := ih (fr := putFwd fr)
                (u := bind u (hueCode m (g.put (s i) b false).1,
                  stateCode r (g.put (s i) b false).2))
                (s := extendBy (g.put (s i) b false).2 s)
                (p := extendBy (g.put (s i) b false).1 p)
                (fwd_put_related r g fr u s p rel i b false)
                (hs false)
              refine ⟨.write i b q,?_,?_⟩
              · simp [compile,e,hq]
              · intro d
                obtain ⟨qd,hqd,hplayd⟩ := ih (fr := putFwd fr)
                  (u := bind u (hueCode m (g.put (s i) b d).1,
                    stateCode r (g.put (s i) b d).2))
                  (s := extendBy (g.put (s i) b d).2 s)
                  (p := extendBy (g.put (s i) b d).1 p)
                  (fwd_put_related r g fr u s p rel i b d)
                  (hs d)
                have same : qd = q := by
                  apply Option.some.inj
                  exact hqd.symm.trans hq
                subst qd
                exact hplayd
      | get =>
          rcases h with ⟨f,hf,hs⟩
          cases e : fr.state x with
          | none =>
              cases q : fr.label x with
              | none =>
                  have bad : (queueGame r g).next .get (u x) (u y) = none := by
                    rw [rel x,rel y]
                    simp [queueGame,fwdValue,e,q,decodeState_ghost]
                  rw [bad] at hf
                  cases hf
              | some z =>
                  have bad : (queueGame r g).next .get (u x) (u y) = none := by
                    rw [rel x,rel y]
                    simp [queueGame,fwdValue,e,q,decodeState_hue]
                  rw [bad] at hf
                  cases hf
          | some i =>
              cases e' : fr.state y with
              | none =>
                  cases q : fr.label y with
                  | none =>
                      have bad : (queueGame r g).next .get (u x) (u y) = none := by
                        rw [rel x,rel y]
                        simp [queueGame,fwdValue,e,e',q,decodeState_code,decodeHue_ghost]
                      rw [bad] at hf
                      cases hf
                  | some z =>
                      have hf' : f = fun _ =>
                          (ghostSlot m, stateCode r (g.get (s i) (p z))) := by
                        have qf := hf
                        rw [rel x,rel y] at qf
                        simp [fwdValue,e,e',q,queue_next_get] at qf
                        exact qf.symm
                      subst f
                      obtain ⟨qg,hq,hqplay⟩ := ih (fr := getFwd fr)
                        (u := bind u (ghostSlot m, stateCode r (g.get (s i) (p z))))
                        (s := extendBy (g.get (s i) (p z)) s) (p := p)
                        (fwd_get_related r g fr u s p rel i z) (hs false)
                      refine ⟨.read i z qg,?_,?_⟩
                      · simp [compile,e,q,hq]
                      · exact hqplay
              | some z =>
                  cases q : fr.label y with
                  | none =>
                      have bad : (queueGame r g).next .get (u x) (u y) = none := by
                        rw [rel x,rel y]
                        simp [queueGame,fwdValue,e,e',decodeState_code,decodeHue_state]
                      rw [bad] at hf
                      cases hf
                  | some z' =>
                      have en : fr.state y ≠ none := by
                        intro hstate
                        rw [hstate] at e'
                        cases e'
                      have impossible : fr.label y = none :=
                        (fr.disjoint y).resolve_left en
                      rw [impossible] at q
                      cases q

theorem plays_lift {α : Type} {m n k l : Nat} (r : Representation α (m + 5))
    (g : Queue.Game α) (br : BackRef n k l) (u : Env (Slot m) n)
    (s : Fin k → α) (p : Fin l → Hue) (w : Queue.Graph k l)
    (rel : BackRelated r br u s p)
    (h : Queue.satisfies g w s p) :
    plays (queueGame r g) (lift br w) u := by
  induction w generalizing n with
  | stop i =>
      change (queueGame r g).accept (u (br.state i)) = true
      rw [rel.2.1 i]
      simp [queueGame,decodeState_code] at h ⊢
      exact h
  | write i b w ih =>
      change ∃ f, (queueGame r g).next (.put b) (u (br.state i)) (u none) = some f ∧
        ∀ d, plays (queueGame r g) (lift (putBack br) w) (bind u (f d))
      refine ⟨fun d => (hueCode m (g.put (s i) b d).1,
        stateCode r (g.put (s i) b d).2),?_,?_⟩
      · rw [rel.2.1 i,rel.1]
        exact queue_next_put r g (s i) b _
      · intro d
        apply ih (br := putBack br)
          (u := bind u (hueCode m (g.put (s i) b d).1,
            stateCode r (g.put (s i) b d).2))
          (s := extendBy (g.put (s i) b d).2 s)
          (p := extendBy (g.put (s i) b d).1 p)
        · exact back_put_related r br u s p rel
            (g.put (s i) b d).1 (g.put (s i) b d).2
        · exact h d
  | read i j w ih =>
      change ∃ f, (queueGame r g).next .get (u (br.state i)) (u (br.label j)) = some f ∧
        ∀ d, plays (queueGame r g) (lift (getBack br) w) (bind u (f d))
      refine ⟨fun _ => (ghostSlot m, stateCode r (g.get (s i) (p j))),?_,?_⟩
      · rw [rel.2.1 i,rel.2.2 j]
        exact queue_next_get r g (s i) (p j)
      · intro d
        apply ih (br := getBack br)
          (u := bind u (ghostSlot m, stateCode r (g.get (s i) (p j))))
          (s := extendBy (g.get (s i) (p j)) s) (p := p)
        · exact back_get_related r br u s p rel (g.get (s i) (p j))
        · exact h

theorem common_graph (M : Queue.Machine m) :
    common (board M) ↔
      ∃ w : Queue.Graph 1 0, Queue.solved Queue.stamp w ∧
        Queue.solved (Queue.dataGame M) w := by
  constructor
  · rintro ⟨p,hp⟩
    have hf := hp false
    have hd := hp true
    have hf' : plays (queueGame (Queue.fifoRep m) Queue.stamp) p
        (begin (ghostSlot m)
          (stateCode (Queue.fifoRep m) Queue.stamp.start)) := by
      simpa [board,queueGame_initial] using hf
    have hd' : plays (queueGame (Queue.dataRep M) (Queue.dataGame M)) p
        (begin (ghostSlot m)
          (stateCode (Queue.dataRep M) (Queue.dataGame M).start)) := by
      simpa [board,queueGame_initial] using hd
    obtain ⟨w,hfw,hfwin⟩ := plays_compile
      (Queue.fifoRep m) Queue.stamp initFwd _ (fun _ => Queue.stamp.start)
      Fin.elim0 p (initFwd_related (Queue.fifoRep m) Queue.stamp) hf'
    obtain ⟨v,hdw,hdwin⟩ := plays_compile
      (Queue.dataRep M) (Queue.dataGame M) initFwd _
      (fun _ => (Queue.dataGame M).start) Fin.elim0 p
      (initFwd_related (Queue.dataRep M) (Queue.dataGame M)) hd'
    have eq : v = w := by
      apply Option.some.inj
      exact hdw.symm.trans hfw
    subst v
    exact ⟨w,by simpa [Queue.solved] using hfwin,by simpa [Queue.solved] using hdwin⟩
  · rintro ⟨w,hf,hd⟩
    refine ⟨lift initBack w,?_⟩
    intro b
    cases b with
    | false =>
        have h : plays (queueGame (Queue.fifoRep m) Queue.stamp)
            (lift initBack w)
            (begin (ghostSlot m)
              (stateCode (Queue.fifoRep m) Queue.stamp.start)) :=
          plays_lift (Queue.fifoRep m) Queue.stamp initBack _
            (fun _ => Queue.stamp.start) Fin.elim0 w
            (initBack_related (Queue.fifoRep m) Queue.stamp) hf
        simpa [board,queueGame_initial] using h
    | true =>
        have h : plays (queueGame (Queue.dataRep M) (Queue.dataGame M))
            (lift initBack w)
            (begin (ghostSlot m)
              (stateCode (Queue.dataRep M) (Queue.dataGame M).start)) :=
          plays_lift (Queue.dataRep M) (Queue.dataGame M) initBack _
            (fun _ => (Queue.dataGame M).start) Fin.elim0 w
            (initBack_related (Queue.dataRep M) (Queue.dataGame M)) hd
        simpa [board,queueGame_initial] using h

theorem board_iff (M : Queue.Machine m) :
    Queue.acceptsQueue M ↔ common (board M) :=
  (Queue.graphs M).trans (common_graph M).symm

end Matching.Adversary.Arena
