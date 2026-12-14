import AdvTreeState

/-! # Compiling programs on trees to bit operations -/

/-! Prove both directions of the simulation, including arbitrary choice and iteration. -/
namespace Matching.Adversary.Run

open Source

theorem compile_iff (p : Prog) {n : Nat} {s t : Store} {x : Tree}
    (hsn : s n = bits x) (habove : blankAbove n s) :
    Exec (compileAt n p) s t ↔
      ∃ y, Eval p x y ∧ outputState n s t y := by
  induction p generalizing n s t x with
  | id =>
      constructor
      · intro h
        change t = s at h
        subst t
        refine ⟨x, rfl, ?_⟩
        exact ⟨hsn, habove, below_refl⟩
      · rintro ⟨y,hy,hout⟩
        change t = s
        have hxy : y = x := hy
        subst y
        apply (store_eq_of_active hout.2.2
          (hsn.trans hout.1.symm) habove hout.2.1).symm
  | erase =>
      simpa [compileAt, eraseAt, Eval] using
        (erase_output (n := n) (s := s) (t := t) (x := x) hsn habove)
  | fst =>
      simpa [compileAt, Eval] using
        (fst_output (n := n) (s := s) (t := t) (x := x) hsn habove)
  | snd =>
      simpa [compileAt, Eval] using
        (snd_output (n := n) (s := s) (t := t) (x := x) hsn habove)
  | isNil =>
      simpa [compileAt, Eval] using
        (isNil_output (n := n) (s := s) (t := t) (x := x) hsn habove)
  | isNode =>
      simpa [compileAt, Eval] using
        (isNode_output (n := n) (s := s) (t := t) (x := x) hsn habove)
  | pair p q ihp ihq =>
      constructor
      · intro h
        change Exec
          (.seq (fork n (n + 1) (n + 2))
            (.seq (compileAt (n + 2) q)
              (.seq (move (n + 2) n)
                (.seq (compileAt (n + 1) p)
                  (.seq (move n (n + 2))
                    (.seq (encodeRaw (n + 1) n)
                      (.seq (.put n false) (encodeRaw (n + 2) n)))))))) s t at h
        rcases h with ⟨a,hfork,hrest⟩
        change (∃ b, Exec (compileAt (n + 2) q) a b ∧ _) at hrest
        rcases hrest with ⟨b,hq,hrest⟩
        change (∃ c, Exec (move (n + 2) n) b c ∧ _) at hrest
        rcases hrest with ⟨c,hmq,hrest⟩
        change (∃ d, Exec (compileAt (n + 1) p) c d ∧ _) at hrest
        rcases hrest with ⟨d,hp,hrest⟩
        change (∃ e, Exec (move n (n + 2)) d e ∧ _) at hrest
        rcases hrest with ⟨e,hmp,hrest⟩
        change (∃ f, Exec (encodeRaw (n + 1) n) e f ∧ _) at hrest
        rcases hrest with ⟨f,henp,hrest⟩
        change (∃ g, Exec (.put n false) f g ∧ _) at hrest
        rcases hrest with ⟨g,hput,henq⟩
        have hfa := (fork_iff (i := n) (j := n + 1) (k := n + 2)
          (by omega) (by omega) (by omega)).mp hfork
        rcases hfa with ⟨ya,za,hya,hza,ha⟩
        have ha_n : a n = [] := by
          rw [ha]
          simp [set]
        have ha_n1 : a (n + 1) = bits x := by
          rw [ha]
          have hh : s (n + 1) = [] := habove (n + 1) (by omega)
          have hy0 : ya = [] := hya.symm.trans hh
          simp [set, hsn, hy0]
        have ha_n2 : a (n + 2) = bits x := by
          rw [ha]
          have hh : s (n + 2) = [] := habove (n + 2) (by omega)
          have hz0 : za = [] := hza.symm.trans hh
          simp [set, hsn, hz0]
        have ha_above2 : blankAbove (n + 2) a := by
          intro i hi
          rw [ha]
          have hi0 : i ≠ n := by omega
          have hi1 : i ≠ n + 1 := by omega
          have hi2 : i ≠ n + 2 := by omega
          simp [set, hi0, hi1, hi2, habove i (by omega)]
        have ha_below : below n s a := by
          rw [ha]
          intro i hi
          have hi0 : i ≠ n := by omega
          have hi1 : i ≠ n + 1 := by omega
          have hi2 : i ≠ n + 2 := by omega
          simp [set, hi0, hi1, hi2]
        rcases (ihq (n := n + 2) (s := a) (t := b) (x := x)
          ha_n2 ha_above2).mp hq with ⟨v,hqeval,hbout⟩
        have hb_n2 : b (n + 2) = bits v := hbout.1
        have hb_above2 : blankAbove (n + 2) b := hbout.2.1
        have hq_below_n : below n a b := by
          intro i hi
          exact hbout.2.2 i (by omega)
        have hb_below : below n s b := below_trans ha_below hq_below_n
        have hb_n : b n = [] := by
          exact (hbout.2.2 n (by omega)).trans ha_n
        have hb_n1 : b (n + 1) = bits x := by
          exact (hbout.2.2 (n + 1) (by omega)).trans ha_n1
        have hmc := (move_iff (i := n + 2) (j := n) (by omega)
          (s := b) (t := c)).mp hmq
        rcases hmc with ⟨w,hw,hc⟩
        have hw0 : w = [] := hw.symm.trans hb_n
        have hc_n : c n = bits v := by
          rw [hc]
          simp [set, hw0, hb_n2]
        have hc_n1 : c (n + 1) = bits x := by
          rw [hc]
          simp [set, hb_n1]
        have hc_n2 : c (n + 2) = [] := by
          rw [hc]
          simp [set]
        have hc_above1 : blankAbove (n + 1) c := by
          intro i hi
          rw [hc]
          by_cases hi2 : i = n + 2
          · subst i; simp [set]
          · have hi0 : i ≠ n := by omega
            have hi1 : i ≠ n + 2 := by omega
            simp [set, hi0, hi1, hb_above2 i (by omega)]
        have hc_below : below n s c := by
          intro i hi
          rw [hc]
          have hi0 : i ≠ n := by omega
          have hi2 : i ≠ n + 2 := by omega
          simp [set, hi0, hi2]
          exact hb_below i hi
        rcases (ihp (n := n + 1) (s := c) (t := d) (x := x)
          hc_n1 hc_above1).mp hp with ⟨u,hpeval,hdout⟩
        have hd_n1 : d (n + 1) = bits u := hdout.1
        have hd_above1 : blankAbove (n + 1) d := hdout.2.1
        have hp_below_n : below n c d := by
          intro i hi
          exact hdout.2.2 i (by omega)
        have hd_below : below n s d := below_trans hc_below hp_below_n
        have hd_n : d n = bits v := by
          exact (hdout.2.2 n (by omega)).trans hc_n
        have hd_n2 : d (n + 2) = [] := hd_above1 (n + 2) (by omega)
        have hmp' := (move_iff (i := n) (j := n + 2) (by omega)
          (s := d) (t := e)).mp hmp
        rcases hmp' with ⟨w2,hw2,he⟩
        have hw20 : w2 = [] := hw2.symm.trans hd_n2
        have he_n : e n = [] := by
          rw [he]
          simp [set]
        have he_n1 : e (n + 1) = bits u := by
          rw [he]
          simp [set, hd_n1]
        have he_n2 : e (n + 2) = bits v := by
          rw [he]
          simp [set, hw20, hd_n]
        have he_above2 : blankAbove (n + 2) e := by
          intro i hi
          rw [he]
          have hi0 : i ≠ n := by omega
          have hi2 : i ≠ n + 2 := by omega
          simp [set, hi0, hi2, hd_above1 i (by omega)]
        have he_below : below n s e := by
          rw [he]
          intro i hi
          have hi0 : i ≠ n := by omega
          have hi2 : i ≠ n + 2 := by omega
          simp [set, hi0, hi2]
          exact hd_below i hi
        have hep := (encode_iff (i := n + 1) (j := n) (by omega)
          (s := e) (t := f) (a := bits u) he_n1).mp henp
        rcases hep with ⟨yf,hyf,hf⟩
        have hyf0 : yf = [] := hyf.symm.trans he_n
        have hf_n : f n = escape (bits u) := by
          rw [hf]
          simp [set, hyf0]
        have hf_n1 : f (n + 1) = [] := by
          simp [hf, set]
        have hf_n2 : f (n + 2) = bits v := by
          simp [hf, set, he_n2]
        have hf_below : below n s f := by
          rw [hf]
          intro i hi
          have hi0 : i ≠ n := by omega
          have hi1 : i ≠ n + 1 := by omega
          simp [set, hi0, hi1]
          exact he_below i hi
        have hf_above_except : ∀ i, n < i → i ≠ n + 2 → f i = [] := by
          intro i hi hnot
          rw [hf]
          by_cases hi1 : i = n + 1
          · subst i; simp [set]
          · have hi0 : i ≠ n := by omega
            have hi2 : i ≠ n + 2 := hnot
            simp [set, hi0, hi1, he_above2 i (by omega)]
        have hg := hput
        change g = set f n (f n ++ [false]) at hg
        have hg_n : g n = escape (bits u) ++ [false] := by
          rw [hg, hf_n]
          simp [set]
        have hg_n1 : g (n + 1) = [] := by
          simp [hg, set, hf_n1]
        have hg_n2 : g (n + 2) = bits v := by
          simp [hg, set, hf_n2]
        have hg_above_except : ∀ i, n < i → i ≠ n + 2 → g i = [] := by
          intro i hi hnot
          rw [hg]
          have hi0 : i ≠ n := by omega
          simp [set, hi0, hf_above_except i hi hnot]
        have hg_below : below n s g := by
          intro i hi
          have hi0 : i ≠ n := by omega
          rw [hg]
          simp [set, hi0]
          exact hf_below i hi
        have henq' := (encode_iff (i := n + 2) (j := n) (by omega)
          (s := g) (t := t) (a := bits v) hg_n2).mp henq
        rcases henq' with ⟨yq,hyq,htfinal⟩
        have hfinal_n : t n = bits (.node u v) := by
          rw [htfinal]
          have hyq0 : yq = escape (bits u) ++ [false] := hyq.symm.trans hg_n
          simp [set, hyq0, bits, frame, List.append_assoc]
        have hfinal_above : blankAbove n t := by
          intro i hi
          rw [htfinal]
          by_cases hi2 : i = n + 2
          · subst i; simp [set]
          · have hi0 : i ≠ n := by omega
            have hi2' : i ≠ n + 2 := by omega
            simp [set, hi0, hi2', hg_above_except i hi hi2']
        have hfinal_below : below n s t := by
          rw [htfinal]
          intro i hi
          have hi0 : i ≠ n := by omega
          have hi2 : i ≠ n + 2 := by omega
          simp [set, hi0, hi2]
          exact hg_below i hi
        exact ⟨.node u v, ⟨u,v,hpeval,hqeval,rfl⟩,
          ⟨hfinal_n,hfinal_above,hfinal_below⟩⟩
      · rintro ⟨y,⟨u,v,hpx,hqx,rfl⟩,hout⟩
        let a := set (set (set s n []) (n + 1) (bits x))
          (n + 2) (bits x)
        let b := set a (n + 2) (bits v)
        let c := set (set b (n + 2) []) n (bits v)
        let d := set c (n + 1) (bits u)
        let e := set (set d n []) (n + 2) (bits v)
        let f := set (set e (n + 1) []) n (escape (bits u))
        let g := set f n (escape (bits u) ++ [false])
        let tg := set (set g (n + 2) []) n
          ((escape (bits u) ++ [false]) ++ escape (bits v))
        have hfa : Exec (fork n (n + 1) (n + 2)) s a := by
          apply fork_input hsn habove
        have ha_n : a n = [] := by simp [a, set]
        have ha_n1 : a (n + 1) = bits x := by
          simp [a, set]
        have ha_n2 : a (n + 2) = bits x := by
          simp [a, set]
        have ha_above2 : blankAbove (n + 2) a := by
          intro i hi
          have hi0 : i ≠ n := by omega
          have hi1 : i ≠ n + 1 := by omega
          have hi2 : i ≠ n + 2 := by omega
          simp [a, set, hi0, hi1, hi2, habove i (by omega)]
        have hbout : outputState (n + 2) a b v := output_set ha_above2
        have hq' := (ihq (n := n + 2) (s := a) (t := b) (x := x)
          ha_n2 ha_above2).mpr ⟨v,hqx,hbout⟩
        have hb_n : b n = [] := by simp [b, a, set]
        have hb_n2 : b (n + 2) = bits v := by simp [b, set]
        have hmq' : Exec (move (n + 2) n) b c := by
          apply move_to_blank (i := n + 2) (j := n) (by omega)
          · exact hb_n
          · exact hb_n2
        have hc_n : c n = bits v := by simp [c, set]
        have hc_n1 : c (n + 1) = bits x := by simp [c, b, a, set]
        have hc_above1 : blankAbove (n + 1) c := by
          intro i hi
          by_cases hi2 : i = n + 2
          · subst i; simp [c, set]
          · have hi0 : i ≠ n := by omega
            have hi2' : i ≠ n + 2 := hi2
            have hh := ha_above2 i (by omega)
            simpa [c, b, set, hi0, hi2'] using hh
        have hdout : outputState (n + 1) c d u := output_set hc_above1
        have hp' := (ihp (n := n + 1) (s := c) (t := d) (x := x)
          hc_n1 hc_above1).mpr ⟨u,hpx,hdout⟩
        have hd_n : d n = bits v := by simp [d, c, set]
        have hd_n2 : d (n + 2) = [] := hdout.2.1 (n + 2) (by omega)
        have hmp' : Exec (move n (n + 2)) d e := by
          apply move_to_blank (i := n) (j := n + 2) (by omega)
          · exact hd_n2
          · exact hd_n
        have he_n : e n = [] := by simp [e, set]
        have he_n1 : e (n + 1) = bits u := by simp [e, d, set]
        have he_n2 : e (n + 2) = bits v := by simp [e, set]
        have henp' : Exec (encodeRaw (n + 1) n) e f := by
          apply (encode_iff (i := n + 1) (j := n) (by omega)
            (s := e) (t := f) (a := bits u) he_n1).mpr
          refine ⟨e n, rfl, ?_⟩
          simp [f, e, he_n]
        have hf_n : f n = escape (bits u) := by
          simp [f, e, set]
        have hput' : Exec (.put n false) f g := by
          change g = set f n (f n ++ [false])
          simp [g, hf_n]
        have hg_n : g n = escape (bits u) ++ [false] := by
          simp [g, f, set]
        have hg_n1 : g (n + 1) = [] := by
          simp [g, f, set]
        have hg_n2 : g (n + 2) = bits v := by
          simp [g, f, e, set]
        have hg_above_except : ∀ i, n < i → i ≠ n + 2 → g i = [] := by
          intro i hi hnot
          by_cases hi1 : i = n + 1
          · subst i; exact hg_n1
          · have hi0 : i ≠ n := by omega
            have hi2 : i ≠ n + 2 := hnot
            have hh : s i = [] := habove i (by omega)
            simp [g, f, e, d, c, b, a, set, hi0, hi1, hi2, hh]
        have henq' : Exec (encodeRaw (n + 2) n) g tg := by
          apply (encode_iff (i := n + 2) (j := n) (by omega)
            (s := g) (t := tg) (a := bits v) hg_n2).mpr
          refine ⟨g n, rfl, ?_⟩
          simp [tg, hg_n]
        have htset : t = set s n (bits (.node u v)) :=
          output_eq_set habove hout
        have htg : tg = set s n (bits (.node u v)) := by
          funext i
          by_cases hi : i < n
          · have hi0 : i ≠ n := by omega
            have hi1 : i ≠ n + 1 := by omega
            have hi2 : i ≠ n + 2 := by omega
            simp [tg, g, f, e, d, c, b, a, set, hi0, hi1, hi2]
          · by_cases hi0 : i = n
            · subst i
              simp [tg, set, bits, frame, List.append_assoc]
            · by_cases hi2 : i = n + 2
              · subst i
                have hh : s (n + 2) = [] := habove (n + 2) (by omega)
                simp [tg, set, hh]
              · have hgt : n < i := by omega
                have hi2' : i ≠ n + 2 := by omega
                have hh : s i = [] := habove i hgt
                simpa [tg, set, hi0, hi2', hg_above_except i hgt hi2'] using hh
        have htgt : tg = t := htg.trans htset.symm
        change Exec
          (.seq (fork n (n + 1) (n + 2))
            (.seq (compileAt (n + 2) q)
              (.seq (move (n + 2) n)
                (.seq (compileAt (n + 1) p)
                  (.seq (move n (n + 2))
                    (.seq (encodeRaw (n + 1) n)
                      (.seq (.put n false) (encodeRaw (n + 2) n)))))))) s t
        refine ⟨a, hfa, ?_⟩
        change (∃ b, Exec (compileAt (n + 2) q) a b ∧ _)
        refine ⟨b, hq', ?_⟩
        change (∃ c, Exec (move (n + 2) n) b c ∧ _)
        refine ⟨c, hmq', ?_⟩
        change (∃ d, Exec (compileAt (n + 1) p) c d ∧ _)
        refine ⟨d, hp', ?_⟩
        change (∃ e, Exec (move n (n + 2)) d e ∧ _)
        refine ⟨e, hmp', ?_⟩
        change (∃ f, Exec (encodeRaw (n + 1) n) e f ∧ _)
        refine ⟨f, henp', ?_⟩
        change (∃ g, Exec (.put n false) f g ∧ _)
        refine ⟨g, hput', ?_⟩
        simpa [htgt] using henq'
  | seq p q ihp ihq =>
      constructor
      · intro h
        change (∃ u, Exec (compileAt n p) s u ∧
          Exec (compileAt n q) u t) at h
        rcases h with ⟨u,hp,hq⟩
        rcases (ihp hsn habove).mp hp with ⟨y,hpy,houtp⟩
        rcases (ihq houtp.1 houtp.2.1).mp hq with ⟨z,hqz,houtq⟩
        exact ⟨z,⟨⟨y,hpy,hqz⟩, output_comp houtp houtq⟩⟩
      · rintro ⟨z,⟨y,hpy,hqz⟩,hout⟩
        let u := set s n (bits y)
        have huout : outputState n s u y := output_set habove
        have huoutq : outputState n u t z := by
          refine ⟨hout.1, hout.2.1, ?_⟩
          intro i hi
          exact (hout.2.2 i hi).trans (set_ne s (by omega) (bits y)).symm
        have hp := (ihp hsn habove).mpr ⟨y,hpy,huout⟩
        have hq := (ihq huout.1 huout.2.1).mpr ⟨z,hqz,huoutq⟩
        change ∃ u, Exec (compileAt n p) s u ∧
          Exec (compileAt n q) u t
        exact ⟨u,hp,hq⟩
  | alt p q ihp ihq =>
      constructor
      · intro h
        change Exec (compileAt n p) s t ∨ Exec (compileAt n q) s t at h
        cases h with
        | inl hp =>
            rcases (ihp hsn habove).mp hp with ⟨z,hz,ho⟩
            exact ⟨z,⟨Or.inl hz,ho⟩⟩
        | inr hq =>
            rcases (ihq hsn habove).mp hq with ⟨z,hz,ho⟩
            exact ⟨z,⟨Or.inr hz,ho⟩⟩
      · rintro ⟨y,hy,hout⟩
        change Exec (compileAt n p) s t ∨ Exec (compileAt n q) s t
        cases hy with
        | inl hp => exact Or.inl ((ihp hsn habove).mpr ⟨y,hp,hout⟩)
        | inr hq => exact Or.inr ((ihq hsn habove).mpr ⟨y,hq,hout⟩)
  | star p ih =>
      constructor
      · intro h
        change Path (Exec (compileAt n p)) s t at h
        have path_fwd : ∀ {a b : Store} {z : Tree},
            a n = bits z → blankAbove n a →
            Path (Exec (compileAt n p)) a b →
            ∃ w, Path (Eval p) z w ∧ outputState n a b w := by
          intro a b z hzn haz hp
          induction hp generalizing z with
          | stop =>
              exact ⟨z, Path.stop, ⟨hzn,haz,below_refl⟩⟩
          | @next a c b hstep htail ihpath =>
              rcases (ih hzn haz).mp hstep with ⟨z1,hstepEval,hout1⟩
              rcases ihpath hout1.1 hout1.2.1 with
                ⟨z2,htailEval,hout2⟩
              exact ⟨z2, Path.next hstepEval htailEval,
                output_comp hout1 hout2⟩
        rcases path_fwd hsn habove h with ⟨y,hy,hout⟩
        exact ⟨y,hy,hout⟩
      · rintro ⟨y,hpath,hout⟩
        change Path (Eval p) x y at hpath
        have path_bwd : ∀ {a : Store} {z w : Tree},
            a n = bits z → blankAbove n a → Path (Eval p) z w →
            ∃ b, Path (Exec (compileAt n p)) a b ∧
              outputState n a b w := by
          intro a z w hzn haz hp
          revert a hzn haz
          induction hp with
          | stop =>
              intro a hzn haz
              exact ⟨a, Path.stop, ⟨hzn,haz,below_refl⟩⟩
          | @next z z1 w hstep htail ihpath =>
              intro a hzn haz
              let c := set a n (bits z1)
              have hcout : outputState n a c z1 := output_set haz
              have hstepM := (ih hzn haz).mpr ⟨z1,hstep,hcout⟩
              rcases ihpath hcout.1 hcout.2.1 with
                ⟨b,htailM,hbout⟩
              exact ⟨b, Path.next hstepM htailM,
                output_comp hcout hbout⟩
        rcases path_bwd hsn habove hpath with ⟨b,hbpath,hbout⟩
        have hbset := output_eq_set habove hbout
        have htset := output_eq_set habove hout
        have hbt : b = t := hbset.trans htset.symm
        change Path (Exec (compileAt n p)) s t
        simpa [hbt] using hbpath

theorem tree_machine (p : Prog) :
    ∃ q : Multi, ∀ x t,
      Exec q (single (bits x)) t ↔
        ∃ y, Eval p x y ∧ t = single (bits y) := by
  refine ⟨compileAt 0 p, ?_⟩
  intro x t
  have hs0 : (single (bits x)) 0 = bits x := by
    simp [single, set]
  have habove0 : blankAbove 0 (single (bits x)) := by
    intro i hi
    have hne : i ≠ 0 := by omega
    simp [single, blank, set, hne]
  constructor
  · intro h
    rcases (compile_iff p hs0 habove0).mp h with ⟨y,hy,hout⟩
    refine ⟨y,hy,?_⟩
    rcases hout with ⟨ht0,htop,hbelow⟩
    funext i
    by_cases hi : i = 0
    · subst i
      simpa [single, set] using ht0
    · have hgt : 0 < i := by omega
      have hh := htop i hgt
      simpa [single, blank, set, hi] using hh
  · rintro ⟨y,hy,rfl⟩
    apply (compile_iff p hs0 habove0).mpr
    refine ⟨y,hy,?_⟩
    refine ⟨?_, ?_, ?_⟩
    · simp [single, set]
    · intro i hi
      have hne : i ≠ 0 := by omega
      simp [single, blank, set, hne]
    · intro i hi
      omega

end Matching.Adversary.Run
