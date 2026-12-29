import Erdos287.Scheme9GRHIsolatedScales

/-!
# A sharper single-scale isolation estimate

The same spacing tolerance and closed sampling window as in Scheme 9 are used.
Only the sampling position and the scale onset are adjusted. The moment
estimates and the upper bound for the first denominator are separate inputs.
-/
namespace Erdos287.Scheme10Isolation

open Finset Scheme5 Scheme9Isolation
variable {L G m : ℕ}

/-- The scale bound includes both the sample onset and the arithmetic obstruction. -/
def fineStart (F : Grid L m) (N₀ : ℕ) : ℕ :=
  1000000*(F.D + F.U + 1) + F.U * (N₀ + BThreshold F.U + 1)

/-- Two prime sites yield an adjacent pair. The common slope s is related
to the integer grid difference x by 9999xs ≤ 10000U ≤ 10001xs. -/
private theorem grid_pair (F : Grid L m) {g h : Fin L} (gh : g.val < h.val)
    (i j : Fin m) :
    let x := h.val - g.val
    ∃ k s : ℕ, k ≤ F.D ∧ k * F.slope g i = s ∧ (k+1) * F.slope h j = s ∧
      9999 * (x*s) ≤ 10000 * F.U ∧ 10000 * F.U ≤ 10001 * (x*s) := by
  have hv : ValidDiff L 1 g h := by unfold ValidDiff Nat.dist; omega
  let q := F.site h j - F.site g i
  obtain ⟨dv,hlo,hhi⟩ := F.spacing g h gh hv i j
  have qp : 0 < q := by
    have := Nat.mul_pos (Nat.sub_pos_of_lt gh) F.step_pos
    dsimp [q]; omega
  obtain ⟨k,hk⟩ := dv
  change F.site g i = q * k at hk
  have hk' : F.site h j = q * (k+1) := by
    rw [Nat.mul_succ, ← hk]; dsimp [q] at qp ⊢; omega
  have size : k ≤ F.D := by
    have hh := Nat.mul_le_mul_right k qp
    have := (F.site_bound g i).2
    omega
  let s := k * F.slope g i
  have hs : q * s = F.U * (1 * F.Δ) := by
    dsimp only [s]; rw [← Nat.mul_assoc, ← hk]
    exact Nat.mul_div_cancel' (F.site_dvd g i)
  have hs' : (k+1) * F.slope h j = s := by
    apply Nat.eq_of_mul_eq_mul_left qp
    rw [hs, ← Nat.mul_assoc, ← hk']
    exact Nat.mul_div_cancel' (F.site_dvd h j)
  refine ⟨k,s,size,rfl,hs',?_⟩
  let x := h.val - g.val
  change 9999 * (x * F.Δ) ≤ 10000*q at hlo
  change 10000*q ≤ 10001 * (x * F.Δ) at hhi
  have a := Nat.mul_le_mul_right s hlo
  have b := Nat.mul_le_mul_right s hhi
  rw [Nat.mul_assoc 10000, hs, one_mul, Nat.mul_assoc 9999, Nat.mul_assoc x,
    Nat.mul_comm F.Δ, ← Nat.mul_assoc x, ← Nat.mul_assoc 9999 (x*s), ← Nat.mul_assoc 10000 F.U] at a
  rw [Nat.mul_assoc 10000, hs, one_mul, Nat.mul_assoc 10001, Nat.mul_assoc x,
    Nat.mul_comm F.Δ, ← Nat.mul_assoc x, ← Nat.mul_assoc 10001 (x*s), ← Nat.mul_assoc 10000 F.U] at b
  exact ⟨Nat.le_of_mul_le_mul_right a F.step_pos,Nat.le_of_mul_le_mul_right b F.step_pos⟩

def fineSample (F : Grid L m) (Y t : ℕ) := (99979 * (t*Y)) / (100000 * F.U)

private theorem sample_bounds (F : Grid L m) {N₀ X Y t : ℕ}
    (big : fineStart F N₀ ≤ X) (xy : X ≤ Y) (ht : 2 ≤ t) :
    N₀ ≤ fineSample F Y t ∧ BThreshold F.U < fineSample F Y t ∧
    ∀ n ∈ sampleWindow (fineSample F Y t), Y < F.U*n ∧
      99979*(t*Y) ≤ 100000*(F.U*n) + 100000*F.U ∧ 1000000*(F.U*n) ≤ 999891*(t*Y) := by
  have hu := F.scale_pos
  have yy := Nat.mul_le_mul_right Y ht
  unfold fineStart at big
  let N := fineSample F Y t
  have low : 99979*(t*Y) < 100000*(F.U*N) + 100000*F.U := by
    have a := Nat.lt_mul_div_succ (99979*(t*Y)) (show 0<100000*F.U by positivity)
    dsimp [N,fineSample]
    rw [Nat.mul_succ, Nat.mul_assoc] at a
    exact a
  have high : 100000*(F.U*N) ≤ 99979*(t*Y) := by
    dsimp [N,fineSample];rw [← Nat.mul_assoc]
    exact Nat.mul_div_le _ _
  have big' : F.U*(N₀ + BThreshold F.U + 1) ≤ F.U*N := by omega
  have large := Nat.le_of_mul_le_mul_left big' hu
  change N₀ ≤ N ∧ BThreshold F.U < N ∧ ∀ n ∈ sampleWindow N, _
  refine ⟨by omega, by omega, ?_⟩
  intro n hn
  obtain ⟨nl,nr⟩ := mem_Icc.mp hn
  have hn' : 10000*n ≤ 10001*N := by omega
  have nl' := Nat.mul_le_mul_left F.U nl
  have nr' := Nat.mul_le_mul_left F.U hn'
  rw [Nat.mul_left_comm, Nat.mul_left_comm F.U 10001] at nr'
  omega

/-- A successful trial at scale Y. Each edge yields an omitted pair at z,z+1
for every exceptional denominator set of maximum at most Y. -/
private theorem omitted_pair (F : Grid L m) {N₀ X Y t : ℕ}
    (big : fineStart F N₀ ≤ X) (xy : X ≤ Y) (ht : 2 ≤ t)
    {n : ℕ} (hn : n ∈ sampleWindow (fineSample F Y t))
    {g h : Fin L} (gh : g.val < h.val)
    (pg : 0 < primeCounts F n g) (ph : 0 < primeCounts F n h) :
    let x := h.val-g.val
    ∃ z : ℕ, 99968*(t*Y) ≤ 100000*(x*z) ∧
      (∀ M ≥ X, t*Y ≤ x*M → z < M) ∧
      ∀ (A : Finset ℕ) (ha : IsExceptionalSet A), A.max' ha.nonempty ≤ Y →
         z ∉ A ∧ z+1 ∉ A := by
  obtain ⟨i,hi⟩ := card_pos.mp pg
  obtain ⟨j,hj⟩ := card_pos.mp ph
  obtain ⟨_,small,box⟩ := sample_bounds F big xy ht
  obtain ⟨size,low,high⟩ := box n hn
  let x := h.val-g.val
  obtain ⟨k,s,hk,hka,hkb,l,u⟩ := grid_pair F gh i j
  change 9999 * (x*s) ≤ 10000 * F.U at l
  change 10000 * F.U ≤ 10001 * (x*s) at u
  have l' := Nat.mul_le_mul_right n l
  have u' := Nat.mul_le_mul_right n u
  rw [Nat.mul_assoc,Nat.mul_assoc x,Nat.mul_assoc 10000] at l'
  rw [Nat.mul_assoc,Nat.mul_assoc 10001,Nat.mul_assoc x] at u'
  have large : 1000000*(F.D+F.U+1) ≤ X := by unfold fineStart at big;omega
  have yy := Nat.mul_le_mul_right Y ht
  refine ⟨s*n+k,?_,?_,?_⟩
  · have ge := Nat.mul_le_mul_left x (Nat.le_add_right (s*n) k)
    change _ ≤ 100000*(x*(s*n+k))
    omega
  · intro M hM mx
    change t*Y ≤ x*M at mx
    have v := Nat.mul_le_mul_left x (show 1000000*k ≤ M by omega)
    rw [Nat.mul_left_comm] at v
    apply Nat.lt_of_mul_lt_mul_left (a:=x)
    rw [Nat.mul_add]
    omega
  · intro A hA ma
    have avoid (g : Fin L) (i : Fin m) (p : Nat.Prime (F.slope g i * n + 1)) :=
      show ∀ a ∈ A, ¬ (F.slope g i*n+1 ∣ a) from by
        have sp : 0 < F.slope g i := Nat.div_pos (Nat.le_of_dvd
          (Nat.mul_pos F.scale_pos (Nat.mul_pos (by decide) F.step_pos))
          (F.site_dvd g i)) (F.site_bound g i).1
        have le : n ≤ F.slope g i * n := by simpa using Nat.mul_le_mul_right n sp
        have bound := Nat.mul_le_mul_left F.U le
        have nl := (mem_Icc.mp hn).1
        apply prime_multiple_excluded hA p (C:=F.U) F.scale_pos _ (by omega)
        rw [Nat.add_mul, Nat.mul_add F.U]
        omega
    constructor
    · intro ha
      apply avoid _ _ (mem_filter.mp hi).2 _ ha
      exact ⟨k,by rw [← hka]; ring⟩
    · intro ha
      apply avoid _ _ (mem_filter.mp hj).2 _ ha
      exact ⟨k+1,by rw [← hkb]; ring⟩

/-- Restrict a grid to its initial consecutive groups. -/
def initial (h : G ≤ L) (i : Fin G) : Fin L := ⟨i.val,i.isLt.trans_le h⟩

/-- The total loss from grid spacing, window width and sampling rounding
is at most 32 parts per 100000. Distances range from d to G−d inclusive. -/
theorem initial_first {d N₀ : ℕ} (F : Grid L m) (h : G ≤ L)
    (hd : 2 ≤ d) (hg : 2*d ≤ G) {μ β : ℝ} (hμ : 0 < μ)
    (margin : (d : ℝ) * G + d * β * μ < G * μ)
    (input : MomentSupply F (initial h) N₀ μ β)
    {A : Finset ℕ} (ha : IsExceptionalSet A)
    (big : fineStart F N₀ ≤ A.max' ha.nonempty) :
    99968*(d*A.max' ha.nonempty) ≤ 100000*((G-d)*(A.min' ha.nonempty-1)) := by
  obtain ⟨w,hw,hc⟩ := input _ (sample_bounds F big le_rfl hd).1
  have test := moment_surplus_of_controlled (by omega) hμ margin hc
  obtain ⟨n,hn,i,j,ij,edge,hp,hq⟩ := pair_of_moment_surplus (by omega) hg hw test
  obtain ⟨z,lo,up,miss⟩ := omitted_pair F big le_rfl hd hn
    (show (initial h i).val < (initial h j).val from ij) hp hq
  unfold ValidDiff at edge
  rw [Nat.dist_eq_sub_of_le ij.le] at edge
  have below := up _ le_rfl (Nat.mul_le_mul_right _ edge.1)
  have both := miss A ha le_rfl
  have lt : z < A.min' ha.nonempty := by
    by_contra! ge
    exact (ha.gap_le_two z ge below).elim both.1 both.2
  exact lo.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul edge.2 (by omega : z ≤ A.min' ha.nonempty-1)))

/-- First grid requested for the lower endpoint. -/
theorem first_601 (F : Grid 1032 m) {N₀ : ℕ}
    (input : MomentSupply F (initial (G:=601) (by decide)) N₀ 1000000 (40045/10000))
    {A : Finset ℕ} (ha : IsExceptionalSet A)
    (big : fineStart F N₀ ≤ A.max' ha.nonempty) :
    14995200*A.max' ha.nonempty ≤ 45100000*(A.min' ha.nonempty-1) := by
  have h := initial_first (d:=150) F _ (by decide) (by decide) (by norm_num)
    (by norm_num) input ha big
  omega

/-- Increasing d allows the same arity argument to pass 0.576. -/
theorem first_701 (F : Grid 1032 m) {N₀ : ℕ}
    (input : MomentSupply F (initial (G:=701) (by decide)) N₀ 1000000 (40045/10000))
    {A : Finset ℕ} (ha : IsExceptionalSet A)
    (big : fineStart F N₀ ≤ A.max' ha.nonempty) :
    17494400*A.max' ha.nonempty ≤ 52600000*(A.min' ha.nonempty-1) := by
  have h := initial_first (d:=175) F _ (by decide) (by decide) (by norm_num)
    (by norm_num) input ha big
  omega

theorem lower_and_arity_701 (F : Grid 1032 m) {N₀ : ℕ}
    (input : MomentSupply F (initial (G:=701) (by decide)) N₀ 1000000 (40045/10000))
    {A : Finset ℕ} (ha : IsExceptionalSet A)
    (big : fineStart F N₀ ≤ A.max' ha.nonempty) :
    (33259/100000)*(A.max' ha.nonempty : ℝ) ≤ (A.min' ha.nonempty : ℝ)-1 ∧
    (57608/100000)*(A.max' ha.nonempty : ℝ) < A.card := by
  have ap := ha.two_le _ (A.min'_mem ha.nonempty)
  have first : 33259*(A.max' ha.nonempty : ℝ) ≤ 100000*((A.min' ha.nonempty-1:ℕ):ℝ) := by
    have lower := first_701 F input ha big
    exact_mod_cast (show 33259*A.max' ha.nonempty ≤ 100000*(A.min' ha.nonempty-1) by omega)
  rw [Nat.cast_sub (by omega : 1 ≤ A.min' ha.nonempty),Nat.cast_one] at first
  have c : (33259/100000)*(A.max' ha.nonempty : ℝ) ≤ (A.min' ha.nonempty : ℝ)-1 := by
    linarith
  have e₂ : (7389056:ℝ)/1000000 < Real.exp 2 := by
    rw [show (2:ℝ)=1+1 by norm_num,Real.exp_add]
    nlinarith [Real.exp_one_gt_d9]
  refine ⟨c,lt_of_le_of_lt ?_ (arity_of_minimum ha (by linarith only [e₂]) c)⟩
  exact mul_le_mul_of_nonneg_right (by linarith only [e₂]) (Nat.cast_nonneg _)

/-- Enter the exact-completion domain. The upper endpoint is a separate
input with its own threshold. The saving κ(M) may decay to zero, and
its positivity is required only from that threshold onward. -/
theorem completion_domain (F : Grid 1032 m) {N₀ X₀ : ℕ} {κ : ℕ → ℝ}
    (input : MomentSupply F (initial (G:=701) (by decide)) N₀ 1000000 (40045/10000))
    (hk : ∀ M ≥ X₀, 0 < κ M)
    (upper : ∀ (B : Finset ℕ) (hb : IsExceptionalSet B), X₀ ≤ B.max' hb.nonempty →
      (B.min' hb.nonempty : ℝ) ≤ (Real.exp (-1) - κ (B.max' hb.nonempty)) * B.max' hb.nonempty)
    {A : Finset ℕ} (ha : IsExceptionalSet A)
    (big : max X₀ (fineStart F N₀) ≤ A.max' ha.nonempty) :
    (A.min' ha.nonempty : ℝ) / A.max' ha.nonempty ∈ Set.Ioc (332/1000) (Real.exp (-1) - κ (A.max' ha.nonempty)) ∧
    (A.min' ha.nonempty : ℝ) / A.max' ha.nonempty < Real.exp (-1) ∧
    (576:ℝ)/1000 < (A.card : ℝ) / A.max' ha.nonempty := by
  obtain ⟨l,r⟩ := max_le_iff.mp big
  obtain ⟨first,count⟩ := lower_and_arity_701 F input ha r
  have pos : (0:ℝ) < A.max' ha.nonempty := by
    have := ha.two_le _ (A.max'_mem ha.nonempty)
    exact_mod_cast (show 0 < A.max' ha.nonempty by omega)
  have up := (div_le_iff₀ pos).mpr (upper A ha l)
  exact ⟨⟨(lt_div_iff₀ pos).mpr (by linarith only [pos,first]),up⟩,
    up.trans_lt (sub_lt_self _ (hk _ l)), (lt_div_iff₀ pos).mpr (by linarith only [pos,count])⟩

end Erdos287.Scheme10Isolation
