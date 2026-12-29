import Erdos287.GroupedMoments
import Erdos287.Scheme7Variance

/-!
# Two-scale isolation with explicit moment inputs

The finite comparison uses 401 consecutive groups for ratios from 1.11 to 2,
and 5 groups selected from a common integer grid for ratios from 2 to 100.
The two moment parameters, and their starting indices, are inputs. In
particular the hypothesis on prime discrepancies is not assumed to imply
the sieve estimates without a separate analytic proof.
-/
namespace Erdos287.Scheme9Isolation
open Finset Scheme5

/-- Explicit progression discrepancy for the von Mangoldt weight. -/
def GRHPrimeDiscrepancyBound (C : ℝ) (X : ℕ) : Prop :=
  0 < C ∧ ∀ n ≥ X, ∀ q : ℕ, 1 ≤ q → ∀ a < q, a.Coprime q →
    |(∑ k ∈ (Icc 1 n).filter (fun k => k % q = a), ArithmeticFunction.vonMangoldt k) -
       (n : ℝ) / q.totient| ≤ C * Real.sqrt n * (Real.log ((q:ℝ)*n))^2

/-- With an explicit progression bound, the absolute sum costs the actual
total variation. This does not bound the other errors in the sieve. -/
theorem grh_weighted_transfer {C : ℝ} {X n : ℕ}
    (H : GRHPrimeDiscrepancyBound C X) (hn : X ≤ n) (T : Finset ℕ)
    (a : ℕ → ℕ) (w : ℕ → ℝ)
    (ha : ∀ q ∈ T, 1 ≤ q ∧ a q < q ∧ (a q).Coprime q) :
    |∑ q ∈ T, w q * ((∑ k ∈ (Icc 1 n).filter (fun k => k % q = a q),
      ArithmeticFunction.vonMangoldt k) - (n : ℝ) / q.totient)| ≤
      ∑ q ∈ T, |w q| * (C * Real.sqrt n * (Real.log ((q:ℝ)*n))^2) := by
  apply (abs_sum_le_sum_abs ..).trans
  apply sum_le_sum
  intro q hq
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left
    (H.2 n hn q (ha q hq).1 _ (ha q hq).2.1 (ha q hq).2.2) (abs_nonneg _)

variable {L G m : ℕ}

abbrev Grid (L m : ℕ) := GroupedConstellation L 1 m

/-- The scale bound includes both the sample onset and the arithmetic obstruction. -/
def start (F : Grid L m) (N₀ : ℕ) : ℕ :=
  10000*(F.D + F.U + 1) + F.U * (N₀ + BThreshold F.U + 1)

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

def sample (F : Grid L m) (Y t : ℕ) := (999 * (t*Y)) / (1000 * F.U)

private theorem sample_bounds (F : Grid L m) {N₀ X Y t : ℕ}
    (big : start F N₀ ≤ X) (xy : X ≤ Y) (ht : 2 ≤ t) :
    N₀ ≤ sample F Y t ∧ BThreshold F.U < sample F Y t ∧
    ∀ n ∈ sampleWindow (sample F Y t), Y < F.U*n ∧
      999*(t*Y) ≤ 1000*(F.U*n) + 1000*F.U ∧ 10000*(F.U*n) ≤ 9992*(t*Y) := by
  have hu := F.scale_pos
  have yy := Nat.mul_le_mul_right Y ht
  unfold start at big
  let N := sample F Y t
  have low : 999*(t*Y) < 1000*(F.U*N) + 1000*F.U := by
    have a := Nat.lt_mul_div_succ (999*(t*Y)) (show 0<1000*F.U by positivity)
    dsimp [N,sample]
    rw [Nat.mul_succ, Nat.mul_assoc] at a
    exact a
  have high : 1000*(F.U*N) ≤ 999*(t*Y) := by
    dsimp [N,sample];rw [← Nat.mul_assoc]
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
    (big : start F N₀ ≤ X) (xy : X ≤ Y) (ht : 2 ≤ t)
    {n : ℕ} (hn : n ∈ sampleWindow (sample F Y t))
    {g h : Fin L} (gh : g.val < h.val)
    (pg : 0 < primeCounts F n g) (ph : 0 < primeCounts F n h) :
    let x := h.val-g.val
    ∃ z : ℕ, 998*(t*Y) ≤ 1000*(x*z) ∧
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
  have large : 10000*(F.D+F.U+1) ≤ X := by unfold start at big;omega
  have yy := Nat.mul_le_mul_right Y ht
  refine ⟨s*n+k,?_,?_,?_⟩
  · have ge := Nat.mul_le_mul_left x (Nat.le_add_right (s*n) k)
    change _ ≤ 1000*(x*(s*n+k))
    omega
  · intro M hM mx
    change t*Y ≤ x*M at mx
    have v := Nat.mul_le_mul_left x (show 10000*k ≤ M by omega)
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

def near (i : Fin 401) : Fin 1032 := ⟨i.val,by omega⟩

/-- Integral grid replacing a compactness argument. The last bin
j=1000 is included for u=100. -/
def far (j : Fin 1001) (i : Fin 5) : Fin 1032 :=
  ⟨if i.val ≤ 2 then 10*i.val else j.val+10*i.val-9, by split <;> omega⟩

def Counts (F : Grid L m) (φ : Fin G → Fin L) (n : ℕ) (i : Fin G) :=
  primeCounts F n (φ i)

def MomentSupply (F : Grid L m) (φ : Fin G → Fin L) (N₀ : ℕ) (μ β : ℝ) : Prop :=
  ∀ N ≥ N₀, ∃ w : ℕ → ℝ, (∀ n ∈ sampleWindow N, 0 ≤ w n) ∧
     ControlledMoments μ β (sampleWindow N) w (Counts F φ)

def NearSupply (F : Grid 1032 m) (N₀ : ℕ) : Prop :=
  MomentSupply F near N₀ 100000 (4005/1000)

def FarSupply (F : Grid 1032 m) (N₀ : ℕ) : Prop :=
  ∀ j : Fin 1001, 20 ≤ j.val → MomentSupply F (far j) N₀ 12 (9/2)

/-- The near layout works for a single scale too. -/
theorem near_pair (F : Grid 1032 m) {N₀ X Y : ℕ} (input : NearSupply F N₀)
    (big : start F N₀ ≤ X) (xy : X ≤ Y) :
    ∃ z < Y, 998*Y ≤ 3010*z ∧
      ∀ (A : Finset ℕ) (ha : IsExceptionalSet A), A.max' ha.nonempty ≤ Y →
         z ∉ A ∧ z+1 ∉ A := by
  obtain ⟨w,hw,hc⟩ := input _ (sample_bounds F big xy (t:=100) (by decide)).1
  have test := moment_surplus_of_controlled (d:=100) (by decide) (by norm_num) (by norm_num) hc
  obtain ⟨n,hn,i,j,ij,edge,hp,hq⟩ := pair_of_moment_surplus (by decide) (by decide) hw test
  obtain ⟨z,lo,up,miss⟩ := omitted_pair F big xy (t:=100) (by decide) hn
    (show (near i).val < (near j).val from ij) hp hq
  unfold ValidDiff at edge
  rw [Nat.dist_eq_sub_of_le ij.le] at edge
  change 998*(100*Y) ≤ 1000*((j.val-i.val)*z) at lo
  have high := up Y xy (Nat.mul_le_mul_right Y edge.1)
  have limit := Nat.mul_le_mul_right z edge.2
  exact ⟨z,high,by omega,miss⟩

theorem first_denominator (F : Grid 1032 m) {N₀ : ℕ} (input : NearSupply F N₀)
    {A : Finset ℕ} (hA : IsExceptionalSet A)
    (big : start F N₀ ≤ A.max' hA.nonempty) :
    998*A.max' hA.nonempty ≤ 3010*(A.min' hA.nonempty-1) := by
  obtain ⟨z,below,lo,miss⟩ := near_pair F input big le_rfl
  have both := miss A hA le_rfl
  have lt : z < A.min' hA.nonempty := by
    by_contra! ge
    exact (hA.gap_le_two z ge below).elim both.1 both.2
  omega

private theorem near_exclude (F : Grid 1032 m) {N₀ X Y : ℕ} (input : NearSupply F N₀)
    (big : start F N₀ ≤ X) (lo : 111*X ≤ 100*Y) (hi : Y ≤ 2*X)
    (ex : ExceptionalMax X) (ey : ExceptionalMax Y) : False := by
  obtain ⟨z,below,low,miss⟩ := near_pair F input big (Y:=Y) (by omega)
  obtain ⟨A,hA,rfl⟩ := ex
  obtain ⟨B,hB,rfl⟩ := ey
  by_cases left : z < A.max' hA.nonempty
  · have both := miss A hA (by omega)
    have := min_bound_36790 hA
    exact (hA.gap_le_two z (by omega) left).elim both.1 both.2
  · have both := miss B hB le_rfl
    have := min_bound_36790 hB
    exact (hB.gap_le_two z (by omega) below).elim both.1 both.2


theorem far_distances {j : Fin 1001} (hj : 20 ≤ j.val) {a b : Fin 5}
    (ab : a.val < b.val) :
    let x := (far j b).val - (far j a).val
    (10 ≤ x ∧ x ≤ 20) ∨ (j.val+1 ≤ x ∧ x ≤ j.val+31) := by
  dsimp [far]
  split_ifs <;> omega

private theorem far_exclude (F : Grid 1032 m) {N₀ X Y : ℕ} (input : FarSupply F N₀)
    (big : start F N₀ ≤ X) (lo : 2*X ≤ Y) (hi : Y ≤ 100*X)
    (ex : ExceptionalMax X) (ey : ExceptionalMax Y) : False := by
  have xp : 0 < X := by unfold start at big;omega
  let j : Fin 1001 := ⟨10*Y/X, Nat.div_lt_of_lt_mul (by omega)⟩
  have jl : 20 ≤ j.val := (Nat.le_div_iff_mul_le xp).mpr (by omega)
  have ju : j.val*X ≤ 10*Y := Nat.div_mul_le_self _ _
  have top : 10*Y ≤ (j.val+1)*X := by
    rw [Nat.mul_comm (j.val+1)]
    exact (Nat.lt_mul_div_succ (10*Y) xp).le
  obtain ⟨w,hw,hc⟩ := input j jl _ (sample_bounds F big (Y:=Y) (by omega) (t:=10) (by decide)).1
  have test := moment_surplus_of_controlled (d:=1) (by decide) (by norm_num) (by norm_num) hc
  obtain ⟨n,hn,i,k,ik,_,hp,hq⟩ := pair_of_moment_surplus (by decide) (by decide) hw test
  have bounds := far_distances jl ik
  have step : (far j i).val < (far j k).val := by omega
  obtain ⟨z,low,up,miss⟩ := omitted_pair F big (Y:=Y) (by omega) (t:=10) (by decide) hn step hp hq
  rcases bounds with inner | cross
  · have high := up Y (by omega) (Nat.mul_le_mul_right Y inner.1)
    have limit := Nat.mul_le_mul_right z inner.2
    obtain ⟨A,hA,rfl⟩ := ey
    have both := miss A hA le_rfl
    have := min_bound_36790 hA
    exact (hA.gap_le_two z (by omega) high).elim both.1 both.2
  · let x := (far j k).val - (far j i).val
    have high := up X le_rfl (top.trans (Nat.mul_le_mul_right X cross.1))
    have xmin : 0 < x := Nat.sub_pos_of_lt step
    have xmax : x*X ≤ j.val*X + 31*X := by
      simpa only [Nat.add_mul] using Nat.mul_le_mul_right X cross.2
    have jx := Nat.mul_le_mul_right X jl
    have zl : 36790*X ≤ 100000*z := by
      apply Nat.le_of_mul_le_mul_left _ xmin
      rw [Nat.mul_left_comm, Nat.mul_left_comm x 100000]
      change 998*(10*Y) ≤ 1000*(x*z) at low
      omega
    obtain ⟨A,hA,rfl⟩ := ex
    have both := miss A hA (by omega)
    have := min_bound_36790 hA
    exact (hA.gap_le_two z (by omega) high).elim both.1 both.2

/-- The two grids may have different group sizes. The near and far
inequalities meet at 2, and the upper endpoint 100 is included. -/
theorem two_scale_isolation {m' : ℕ} (F : Grid 1032 m) (H : Grid 1032 m')
    {N₀ N₁ : ℕ} (small : NearSupply F N₀) (large : FarSupply H N₁)
    {X Y : ℕ} (big : max (start F N₀) (start H N₁) ≤ X)
    (lo : 111*X ≤ 100*Y) (hi : Y ≤ 100*X) (ex : ExceptionalMax X) :
    ¬ ExceptionalMax Y := by
  intro ey
  by_cases mid : Y ≤ 2*X
  · exact near_exclude F small (max_le_iff.mp big).1 lo mid ex ey
  · exact far_exclude H large (max_le_iff.mp big).2 (by omega) hi ex ey

/-- Every nonempty exceptional subset of a dyadic interval fits in the
half-open interval with left endpoint its least element and ratio 111/100. -/
theorem dyadic_cluster (F : Grid 1032 m)
    {N₀ X : ℕ} (small : NearSupply F N₀) (big : start F N₀ ≤ X)
    (present : ∃ Y ∈ Icc X (2*X), ExceptionalMax Y) :
    ∃ a ∈ Icc X (2*X), ExceptionalMax a ∧
      ∀ b ∈ Icc X (2*X), ExceptionalMax b → a ≤ b ∧ 100*b < 111*a := by
  classical
  let E := (Icc X (2*X)).filter ExceptionalMax
  have ne : E.Nonempty := by
    obtain ⟨y,h,e⟩ := present
    exact ⟨y,mem_filter.mpr ⟨h,e⟩⟩
  obtain ⟨am,ea⟩ := mem_filter.mp (E.min'_mem ne)
  refine ⟨_,am,ea,?_⟩
  intro b bm eb
  refine ⟨E.min'_le b (mem_filter.mpr ⟨bm,eb⟩),?_⟩
  by_contra! wide
  have low := (mem_Icc.mp am).1
  have high := (mem_Icc.mp bm).2
  exact near_exclude F small (big.trans low) wide (by omega) ea eb


private theorem sum_recip_Ioc_lt_log {a b : ℕ} (ha : 0 < a) (hab : a < b) :
    (∑ m ∈ Finset.Ioc a b, (1 : ℝ) / m) < Real.log ((b : ℝ) / a) := by
  let F (m : ℕ) := Real.log ((m : ℝ) - 1)
  have hb := ha.trans hab
  have tel : (∑ m ∈ Ioc a b, (F (m+1) - F m)) = Real.log ((b : ℝ) / a) := by
    rw [← Ico_add_one_add_one_eq_Ioc, sum_Ico_sub F (Nat.add_le_add_right hab.le 1),
      Real.log_div (by positivity) (by positivity)]
    simp [F]
  rw [← tel]
  refine sum_lt_sum_of_nonempty ⟨b, mem_Ioc.mpr ⟨hab, le_rfl⟩⟩ fun m hm => ?_
  have hm1 : (1 : ℝ) < m := by exact_mod_cast (show 1 ≤ a from ha).trans_lt (mem_Ioc.mp hm).1
  have hm0 : (0 : ℝ) < m := by linarith
  have hp : (0 : ℝ) < m - 1 := by linarith
  have step := Real.log_lt_sub_one_of_pos (div_pos hp hm0)
    ((div_lt_one hm0).mpr (by linarith)).ne
  rw [Real.log_div hp.ne' hm0.ne', show ((m : ℝ)-1)/m - 1 = -(1/(m : ℝ)) by
    field_simp; ring] at step
  simp only [F, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
  linarith


open Scheme2

private theorem step_majorant {a : ℕ} (S : Finset ℕ)
    (low : ∀ n ∈ S, a ≤ n) :
    (∑ n ∈ S, (1:ℝ)/((n:ℝ)+1)) ≤ ∑ n ∈ Ioc a (a+S.card), (1:ℝ)/n := by
  let s := S.orderEmbOfFin rfl
  let f : Fin S.card → ℕ := fun i => a + i.val + 1
  have si (i : Fin S.card) : a + i.val ≤ s i := by
    obtain ⟨i,hi⟩ := i
    induction i with
    | zero => exact low _ (S.orderEmbOfFin_mem rfl _)
    | succ i ih =>
      have mono := s.strictMono (show (⟨i, by omega⟩ : Fin S.card) < ⟨i+1,hi⟩ from Nat.lt_succ_self i)
      have prev := ih (by omega)
      change a + i ≤ s ⟨i,by omega⟩ at prev
      change a + (i+1) ≤ s ⟨i+1,hi⟩
      omega
  have hf : Function.Injective f := by
    intro i j he
    apply Fin.ext
    dsimp [f] at he;omega
  have incl : univ.image f ⊆ Ioc a (a+S.card) := by
    intro n hn
    obtain ⟨i,_,rfl⟩ := mem_image.mp hn
    exact mem_Ioc.mpr (by dsimp [f];omega)
  calc
    _ = ∑ i : Fin S.card, (1:ℝ)/((s i:ℝ)+1) := by
      have hei : univ.image s = S := S.image_orderEmbOfFin_univ rfl
      conv_lhs => rw [← hei, sum_image s.injective.injOn]
    _ ≤ ∑ i : Fin S.card, (1:ℝ)/(f i:ℝ) := by
      refine sum_le_sum fun i _ => one_div_le_one_div_of_le ?_ ?_
      · exact_mod_cast (show 0 < f i by dsimp [f];omega)
      · exact_mod_cast (show f i ≤ s i + 1 from Nat.add_le_add_right (si i) 1)
    _ = ∑ n ∈ univ.image f, (1:ℝ)/n := by rw [sum_image hf.injOn]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg incl (fun _ _ _ => by positivity)

private theorem log_strict {a b : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) :
    1/(a:ℝ) + ∑ n ∈ Ioc a b, (1:ℝ)/n < Real.log ((b:ℝ)/((a:ℝ)-1)) := by
  have h := sum_recip_Ioc_lt_log (a:=a-1) (b:=b) (by omega) (by omega)
  have e : Ioc (a-1) b = Icc a b := by ext n; simp only [mem_Ioc,mem_Icc]; omega
  rw [e,← add_sum_Ioc_eq_sum_Icc hab, Nat.cast_sub (by omega : 1 ≤ a),Nat.cast_one] at h
  exact h

/-- An exact version of the quadratic envelope, with a−1 in place of a. -/
theorem exact_quadratic_envelope {A : Finset ℕ} (ha : IsExceptionalSet A) :
    let a := (A.min' ha.nonempty : ℝ)
    let M := (A.max' ha.nonempty : ℝ)
    Real.exp 2 * (a-1)^2 < M*(2*(a-1)+2*A.card-M) := by
  let a := A.min' ha.nonempty
  let M := A.max' ha.nonempty
  let U := unitSteps A
  have al : 2 ≤ a := ha.two_le _ (A.min'_mem _)
  have am : a ≤ M := A.min'_le _ (A.max'_mem _)
  have steps := step_majorant (a:=a) (unitStepFinset A)
    (fun n hn => A.min'_le _ (mem_filter.mp hn).1)
  have upper := (Rat.cast_le (K:=ℝ)).mpr (Scheme3.harmonic_unitStep_upper ha)
  push_cast at upper
  have h : (2:ℝ) < Real.log ((M:ℝ)/((a:ℝ)-1)) +
      Real.log (((a+U:ℕ):ℝ)/((a:ℝ)-1)) := by
    refine lt_of_le_of_lt ?_ (add_lt_add (log_strict al am) (log_strict al (Nat.le_add_right a U)))
    dsimp [a,M,U,unitSteps] at *
    rw [show (2:ℝ)/(A.min' ha.nonempty : ℝ) = 1/(A.min' ha.nonempty : ℝ)+1/(A.min' ha.nonempty : ℝ) by ring] at upper
    linarith only [upper,steps]
  have haR : (1:ℝ) < a := by exact_mod_cast (show 1<a by omega)
  have ap : (0:ℝ) < (a:ℝ)-1 := by linarith
  have mp : (0:ℝ)<M := by exact_mod_cast (show 0<M by omega)
  have up : (0:ℝ)<(a+U:ℕ) := by exact_mod_cast (show 0<a+U by omega)
  rw [← Real.log_mul (by positivity) (by positivity), div_mul_div_comm, ← pow_two] at h
  have result := (lt_div_iff₀ (pow_pos ap _)).mp ((Real.lt_log_iff_exp_lt (by positivity)).mp h)
  have identity : (a:ℝ)+2*(A.card:ℝ) = (M:ℝ)+U+2 := by
    have step : a + 2*(A.card-1) = M + U := Scheme3.min_add_two_mul_card_sub_one ha
    have pos := card_pos.mpr ha.nonempty
    exact_mod_cast (show a + 2*A.card = M+U+2 by omega)
  rw [Nat.cast_add,show (a:ℝ)+U = 2*((a:ℝ)-1)+2*A.card-M by linarith] at result
  exact result

/-- An explicit first-term bound feeds a lower bound for cardinality. -/
theorem arity_of_minimum {A : Finset ℕ} (ha : IsExceptionalSet A)
    {c : ℝ} (hc : 1 ≤ Real.exp 2*c)
    (first : c*(A.max' ha.nonempty : ℝ) ≤ (A.min' ha.nonempty : ℝ)-1) :
    (1/2-c+Real.exp 2*c^2/2)*(A.max' ha.nonempty : ℝ) < A.card := by
  let M : ℝ := A.max' ha.nonempty
  let x : ℝ := (A.min' ha.nonempty : ℝ)-1
  have mp : 0 < M := by
    have le := ha.two_le _ (A.max'_mem ha.nonempty)
    dsimp [M]
    exact_mod_cast (show 0 < A.max' ha.nonempty by omega)
  have h : Real.exp 2*x^2 < M*(2*x+2*A.card-M) := exact_quadratic_envelope ha
  change c*M ≤ x at first
  have e := Real.exp_pos 2
  have diff : 0 ≤ (x-c*M)*(Real.exp 2*(x+c*M)-2*M) := by
    apply mul_nonneg (sub_nonneg.mpr first)
    linarith only [mul_le_mul_of_nonneg_left first e.le,mul_le_mul_of_nonneg_right hc mp.le]
  change _ * M < (A.card:ℝ)
  apply lt_of_mul_lt_mul_left _ mp.le
  linarith only [diff,h]

theorem isolated_arity (F : Grid 1032 m) {N₀ : ℕ} (input : NearSupply F N₀)
    {A : Finset ℕ} (ha : IsExceptionalSet A)
    (big : start F N₀ ≤ A.max' ha.nonempty) :
    (1/2-998/3010+Real.exp 2*(998/3010)^2/2)*(A.max' ha.nonempty : ℝ) < A.card := by
  apply arity_of_minimum ha
  · rw [show (2:ℝ)=1+1 by norm_num,Real.exp_add]
    nlinarith [Real.exp_one_gt_d9]
  · have lower := first_denominator F input ha big
    have ap := ha.two_le _ (A.min'_mem ha.nonempty)
    have aux : 998*(A.max' ha.nonempty : ℝ) ≤ 3010*((A.min' ha.nonempty-1:ℕ):ℝ) := by
      exact_mod_cast lower
    rw [Nat.cast_sub (by omega : 1 ≤ A.min' ha.nonempty),Nat.cast_one] at aux
    linarith


/-- For every G=5,d=1 admissible level b, the support budget and the
simplex Cauchy inequality already rule out K≤10000, independently of
the second moment. Here σ is the normalized first moment KJ/I. -/
theorem small_kernel_obstruction {K : ℕ} {δ b σ : ℝ} (lo : 2 ≤ K)
    (hi : K ≤ 10000) (hb : 2/5 < b) (budget : b + 2*δ < 1/2) (pos : 0 ≤ δ)
    (cauchy : σ ≤ δ*K*Real.log K/(K-1 : ℝ)) : σ < 1 := by
  have hp : (2:ℝ) ≤ K := by exact_mod_cast lo
  have upper : (K:ℝ) ≤ 10000 := by exact_mod_cast hi
  have hk : (0:ℝ) < K := by linarith
  have hde : δ < 1/20 := by linarith
  have hlog : Real.log K < 10 := by
    apply (Real.log_lt_iff_lt_exp hk).mpr
    have pe := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 27/10)
      (show (27:ℝ)/10 ≤ Real.exp 1 by linarith [Real.exp_one_gt_d9]) 10
    rw [← Real.exp_nat_mul] at pe
    norm_num at pe
    linarith
  apply cauchy.trans_lt
  rw [div_lt_one (by linarith : 0 < (K:ℝ)-1)]
  linarith only [mul_le_mul_of_nonneg_left hlog.le (mul_nonneg pos hk.le),
      mul_lt_mul_of_pos_right hde hk,hp]

/-- Transport the single-target asymptotic input to the arity envelope,
keeping the same explicit threshold. -/
theorem arity_epsilon {A : Finset ℕ} (ha : IsExceptionalSet A) {ε : ℝ}
    (ep : 0 < ε) (es : ε ≤ 1/3)
    (h : (1/3-ε/4)*(A.max' ha.nonempty : ℝ) ≤ (A.min' ha.nonempty : ℝ)-1) :
    (1/3-ε)*(A.max' ha.nonempty : ℝ) < A.min' ha.nonempty ∧
    (1/6+Real.exp 2/18-ε)*(A.max' ha.nonempty : ℝ) < A.card := by
  have mp : (0:ℝ) < A.max' ha.nonempty := by
    have le := ha.two_le _ (A.max'_mem ha.nonempty)
    exact_mod_cast (show 0 < A.max' ha.nonempty by omega)
  have bounds : 7 ≤ Real.exp 2 ∧ Real.exp 2 ≤ 9 := by
    rw [show (2:ℝ) = 1+1 by norm_num, Real.exp_add]
    constructor <;> nlinarith [Real.exp_one_gt_d9,Real.exp_one_lt_d9]
  have hc : 1 ≤ Real.exp 2*(1/3-ε/4) := by nlinarith [bounds.1]
  refine ⟨by linarith only [h,mul_pos ep mp], lt_of_le_of_lt ?_ (arity_of_minimum ha hc h)⟩
  apply mul_le_mul_of_nonneg_right _ mp.le
  linarith only [mul_le_mul_of_nonneg_right bounds.2 ep.le,
    mul_nonneg (Real.exp_pos 2).le (sq_nonneg ε),ep]

end Erdos287.Scheme9Isolation
