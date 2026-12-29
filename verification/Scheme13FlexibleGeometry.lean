import verification.Scheme13RootControl
import Erdos287.Scheme13Near

/-! The geometric argument of Scheme13Omission.force needs just one
successful dimension. It has no lower bound G > 4d of its own. -/
namespace Erdos287.Scheme13FlexibleGeometry
open Filter Finset Real Scheme5 Scheme6 Scheme9Isolation
open Scheme13Spacing Scheme13Sampling Scheme13UnconditionalClosure
open Scheme13Omission Scheme13RootControl Scheme13Near
noncomputable section

variable {G d m : ℕ}

set_option maxHeartbeats 1500000 in
theorem force_at (mp : 0 < m) (supply : Supply G d m) (p : Plan G d) :
    ∀ᶠ Y : ℕ in atTop, ∃ g h, edge d g h ∧
      ∃ z : ℕ, p.lower g h * Y < z ∧ (z:ℝ) < p.upper g h * Y ∧ Missing Y z := by
  obtain ⟨B,hB,mono,fit⟩ := choose_scale p
  let L := (∑ g, row p.c B g)+1
  let φ : Fin G → Fin L := fun g => ⟨row p.c B g,Nat.lt_succ_of_le
    (single_le_sum (f:=row p.c B) (fun _ _ => Nat.zero_le _) (mem_univ g))⟩
  have inc : StrictMono φ := fun _ _ h => mono h
  obtain ⟨F,t,o⟩ := exists_tight_constellation L 1 m mp
  have S := supply (fun z => F.slope (φ z.1) z.2) (fun _ => positive F _ _)
    (grid_injective F o inc.injective) (short B hB)
  have grow := start_grows F.scale_pos hB
  have good : ∀ᶠ Y : ℕ in atTop, ∀ g h, edge d g h →
      p.lower g h*(((φ h).val:ℝ)-(φ g).val+1)*Y+F.U < (B:ℝ)*Y ∧
      ((B:ℝ)+1)*Y+F.D < p.upper g h*(((φ h).val:ℝ)-(φ g).val-1)*Y := by
    refine eventually_all.mpr fun g => eventually_all.mpr fun h => ?_
    by_cases gh : edge d g h
    · exact (margins F.U F.D (fit g h gh).1 (fit g h gh).2).mono (fun _ hh _ => hh)
    · exact Eventually.of_forall fun _ e => False.elim (gh e)
  filter_upwards [grow.eventually S,grow.eventually (eventually_gt_atTop (BThreshold F.U)),
    eventually_ge_atTop F.U,good] with Y hs hb hy hh
  obtain ⟨n,hn,g,h,gh,ed,⟨i,pi⟩,j,pj⟩ := hs
  have he : edge d g h := by
    unfold ValidDiff at ed
    rw [Nat.dist_eq_sub_of_le gh.le] at ed
    exact ⟨gh,ed⟩
  have hgh : (φ g).val < (φ h).val := inc (show g < h from gh)
  obtain ⟨hY,nl,nu⟩ := sampling F.scale_pos hB hy hn
  have nb : BThreshold F.U < n := hb.trans_le (mem_Icc.mp hn).1
  obtain ⟨z,eq,miss⟩ := site_pair F o hY nb hgh (i:=i) (j:=j) pi pj
  obtain ⟨a,b,_⟩ := p.fits g h he
  obtain ⟨sl,su⟩ := spacings F t hgh i j
  obtain ⟨ml,mu⟩ := hh g h he
  have hp := Nat.sub_pos_of_lt (o.2.1 _ _ hgh i j)
  have result := locate a b hp F.step_pos (F.site_bound (φ g) i).2 sl su ml mu nl nu eq
  exact ⟨g,h,he,z,result.1,result.2,miss⟩


theorem equal_at {c : ℝ} (hc : 0 < c) (hl : c*((G-d:ℕ):ℝ) < d)
    (mp : 0 < m) (supply : Supply G d m) :
    ∀ᶠ Y : ℕ in atTop, ∃ z : ℕ, c*Y < z ∧ (z:ℝ) < Y ∧ Missing Y z := by
  obtain ⟨t,ht,ht'⟩ := exists_between hl
  have tp : 0 < t := lt_of_le_of_lt (by positivity) ht
  let p : Plan G d := {
    c := fun g => g.val/t
    nn := fun g => by positivity
    mono := by
      intro g h e
      exact div_lt_div_of_pos_right (Nat.cast_lt.mpr e) tp
    lower := fun _ _ => c
    upper := fun _ _ => 1
    fits := by
      intro g h e
      have a : (d:ℝ)+g.val ≤ h.val := by
        have : d + g.val ≤ h.val := by unfold edge at e; omega
        exact_mod_cast this
      have b : (h.val:ℝ) ≤ g.val + ((G-d:ℕ):ℝ) := by
        have : h.val ≤ g.val+(G-d) := by unfold edge at e; omega
        exact_mod_cast this
      refine ⟨hc,zero_lt_one,?_,?_⟩
      · rw [← sub_div,← mul_div_assoc,div_lt_iff₀ tp,one_mul]
        exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (by linarith) hc.le) ht
      · rw [one_mul,← sub_div,lt_div_iff₀ tp,one_mul]
        linarith }
  filter_upwards [force_at mp supply p] with y h
  obtain ⟨g,j,_,z,hl,hh,miss⟩ := h
  exact ⟨z,hl,by simpa [p] using hh,miss⟩

theorem finite (hd : d ≤ G) (hg : (G:ℝ) < (1+exp 1)*d)
    (mp : 0 < m) (supply : Supply G d m) :
    {M : ℕ | ExceptionalMax M}.Finite ∧ {k : ℕ | ExceptionalArity k}.Finite := by
  have h : (1/exp 1)*((G-d:ℕ):ℝ) < d := by
    rw [Nat.cast_sub hd,div_mul_eq_mul_div,div_lt_iff₀ (exp_pos _)]
    linarith
  apply Scheme13Average.finite_of_eventual
  filter_upwards [equal_at (by positivity) h mp supply] with M hM
  obtain ⟨z,l,u,miss⟩ := hM
  exact rule_out miss le_rfl (by simpa only [one_div,inv_mul_eq_div] using l.le) u

end
end Erdos287.Scheme13FlexibleGeometry
