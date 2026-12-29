import Erdos287.Scheme13Supply
import Erdos287.Scheme13Sampling

/-! The prescribed-distance construction. A single pair of adjacent integers
is omitted for every exceptional representation with maximum at most Y. -/
namespace Erdos287.Scheme13Omission
open Filter Finset Real Scheme5 Scheme6 Scheme9Isolation Scheme13Supply
open Scheme13Spacing Scheme13Sampling Scheme13UnconditionalClosure
noncomputable section

variable {G d L m B n Y : ℕ}

def Missing (Y z : ℕ) :=
  ∀ A : Finset ℕ, ∀ ha : IsExceptionalSet A, A.max' ha.nonempty ≤ Y → z ∉ A ∧ z+1 ∉ A

theorem no_site_multiple (F : Grid L m) (hy : Y ≤ F.U*n) (hb : BThreshold F.U < n)
    {g : Fin L} {i : Fin m} (p : Nat.Prime (F.slope g i*n+1))
    {A : Finset ℕ} (ha : IsExceptionalSet A) (hm : A.max' ha.nonempty ≤ Y) :
    ∀ a ∈ A, ¬ (F.slope g i*n+1 ∣ a) := by
  have le := Nat.le_mul_of_pos_left n (positive F g i)
  have bound := Nat.mul_le_mul_left F.U le
  apply prime_multiple_excluded ha p (C:=F.U) F.scale_pos _ (by omega)
  rw [Nat.add_mul, Nat.mul_add F.U]
  omega

theorem site_pair (F : Grid L m) (o : OrderedSites F) (hy : Y ≤ F.U*n)
    (hb : BThreshold F.U < n) {g h : Fin L} (gh : g.val < h.val) {i j : Fin m}
    (pg : Nat.Prime (F.slope g i*n+1)) (ph : Nat.Prime (F.slope h j*n+1)) :
    let q := F.site h j-F.site g i
    ∃ z, q*z = F.U*n*F.Δ + F.site g i ∧ Missing Y z := by
  intro q
  have lt := o.2.1 g h gh i j
  have qp : 0 < q := Nat.sub_pos_of_lt lt
  obtain ⟨k,hk⟩ := o.2.2 g h i j lt
  change F.site g i = q*k at hk
  have hk' : F.site h j = q*(k+1) := by
    rw [Nat.mul_succ,← hk]
    unfold q; omega
  let z := k*(F.slope g i*n+1)
  have eq : q*z = F.U*n*F.Δ + F.site g i := by
    unfold z
    rw [← mul_assoc,← hk,mul_add,← mul_assoc,slope_identity]
    ring
  have eq' : (k+1)*(F.slope h j*n+1) = z+1 := by
    apply Nat.eq_of_mul_eq_mul_left qp
    rw [← mul_assoc,← hk',mul_add,← mul_assoc,slope_identity,Nat.mul_one,
      Nat.mul_succ q z,eq]
    have step : F.site g i+q=F.site h j := by unfold q; omega
    rw [← step]
    ring
  refine ⟨z,eq,?_⟩
  intro A ha hm
  constructor
  · intro hz
    exact no_site_multiple F hy hb pg ha hm z hz (dvd_mul_left _ _)
  · intro hz
    exact no_site_multiple F hy hb ph ha hm (z+1) hz ⟨k+1,by rw [mul_comm,eq']⟩

theorem spacings (F : Grid L m) (t : TightSpacing F) {g h : Fin L}
    (gh : g.val < h.val) (i j : Fin m) :
    let q := F.site h j-F.site g i
    let x := (h.val:ℝ)-g.val
    (x-1)*F.Δ ≤ (q:ℝ) ∧ (q:ℝ) ≤ (x+1)*F.Δ := by
  intro q x
  obtain ⟨lo,hi⟩ := t g h gh i j
  have l : (h.val-g.val)*F.Δ ≤ q + F.Δ := by dsimp [q]; omega
  have u : q ≤ (h.val-g.val)*F.Δ + F.Δ := by dsimp [q]; omega
  have l' : (((h.val-g.val:ℕ):ℝ))*F.Δ ≤ q + (F.Δ:ℝ) := by exact_mod_cast l
  have u' : (q:ℝ) ≤ ((h.val-g.val:ℕ):ℝ)*F.Δ + F.Δ := by exact_mod_cast u
  rw [Nat.cast_sub gh.le] at l' u'
  dsimp [x]
  constructor <;> linarith

set_option maxHeartbeats 1500000 in
theorem force (hd : 0 < d) (hg : 4*d < G) (p : Plan G d) :
    ∀ᶠ Y : ℕ in atTop, ∃ g h, edge d g h ∧
      ∃ z : ℕ, p.lower g h * Y < z ∧ (z:ℝ) < p.upper g h * Y ∧ Missing Y z := by
  obtain ⟨B,hB,mono,fit⟩ := choose_scale p
  obtain ⟨m,supply,mp⟩ := ((row_supply hd hg).and (eventually_gt_atTop 0)).exists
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

end
end Erdos287.Scheme13Omission
