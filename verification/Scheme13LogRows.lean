import verification.Scheme13Adaptive
import Erdos287.Scheme13LowLimit

/-! Fiber the finite signed rows by their squarefree varying part before
taking absolute values. The dilation includes both slope and presieve. -/
namespace Erdos287.Scheme13LogRows
open Finset Real Filter Topology Erdos287GapTheory ElliottHalberstamConjecture
open Erdos287GapTheory.AffineSieve LocalModel Scheme10Far Scheme11Grouped
open Scheme12Fibers Scheme13SignedRows Scheme13Packets Scheme13Endpoint Scheme13Strip
open Scheme13Adaptive (acceptable saving)
open scoped Classical
noncomputable section

variable {σ : Type*} {k a : ℕ} {B : ℝ} {F : Batch σ}

structure Controlled (k a : ℕ) (B : ℝ) (F : Batch σ) : Prop where
  bound : 2 < F.x
  pos : 0 < F.base
  amp : 0 ≤ B
  row : ∀ t ∈ F.rows, Squarefree (F.part t) ∧
    acceptable k a F.x F.base (F.part t) ∧
    F.residue t < F.base * F.part t ∧ (F.residue t).Coprime (F.base * F.part t)
  cost : ∀ q, ∑ t ∈ F.rows.filter (fun t => F.part t = q), |F.weight t| ≤
      B * (k:ℝ)^q.primeFactors.card

lemma error_le {x q r : ℕ} (hp : 0 < q) (hc : r.Coprime q) : |error x q r| ≤ E x q := by
  let : NeZero q := ⟨hp.ne'⟩
  have h := le_ciSup (Finite.bddAbove_range (fun z : (ZMod q)ˣ =>
    |(x.primeCountingMod q z:ℝ) - (x.primeCounting:ℝ) / q.totient|)) (ZMod.unitOfCoprime r hc)
  simpa only [E,error,ZMod.coe_unitOfCoprime] using h

theorem signed_saving (k a : ℕ) (ha : 0 < a) :
    ∃ c > (0:ℝ), ∀ (F : Batch σ) (B : ℝ), Controlled k a B F →
      |signed F| ≤ c * (B * (F.x / (log F.x)^a)) := by
  obtain ⟨c,hc,bv⟩ := saving k a ha
  refine ⟨c,hc,?_⟩
  intro F B p
  let S := F.rows.image F.part
  have facts (q : ℕ) (hq : q ∈ S) : Squarefree q ∧ acceptable k a F.x F.base q := by
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hq
    exact ⟨(p.row t ht).1,(p.row t ht).2.1⟩
  have b := bv _ p.bound _ p.pos S (fun q hq => (facts q hq).1) (fun q hq => (facts q hq).2)
  have mq : ∀ t ∈ F.rows, F.part t ∈ S := fun _ ht => mem_image_of_mem _ ht
  unfold signed
  rw [← sum_fiberwise_of_maps_to mq]
  refine (abs_sum_le_sum_abs ..).trans ?_
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left b p.amp).trans_eq (by ring))
  rw [mul_sum]
  refine sum_le_sum fun q hq => ?_
  have pos := Nat.mul_pos p.pos (Nat.pos_of_ne_zero (facts q hq).1.ne_zero)
  have hn := count_error_minorant (x:=F.x) pos
  rw [mul_comm (E F.x _),← mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (p.cost q) hn)
  rw [sum_mul]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun t ht => ?_)
  obtain ⟨u,v⟩ := mem_filter.mp ht
  have r := (p.row t u).2.2.2
  rw [v] at r
  rw [abs_mul,v]
  exact mul_le_mul_of_nonneg_left (error_le pos r) (abs_nonneg _)

theorem dispersion {α : Type*} {l : Filter α} {F : α → Batch σ} {B H : α → ℝ}
    (ha : 0 < a) (data : ∀ᶠ i in l, 0 < H i ∧ Controlled k a (B i) (F i))
    (cost : Tendsto (fun i => B i * ((F i).x / (log (F i).x)^a) / H i) l (𝓝 0)) :
    Tendsto (fun i => signed (F i) / H i) l (𝓝 0) := by
  obtain ⟨c,_,est⟩ := signed_saving (σ:=σ) k a ha
  have lim := cost.const_mul c
  rw [mul_zero] at lim
  rw [tendsto_zero_iff_abs_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ lim
  filter_upwards [data] with i hi
  rw [Function.comp_apply,abs_div,abs_of_pos hi.1, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (est _ _ hi.2) hi.1.le
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → ℕ}
  {i j : ι} {P T K x : ℕ} {R : RosserCut} {l : (ι → ℕ) → ℝ}


def paid (A d e : ι → ℕ) (i : ι) (P x t : ℕ) :=
  acceptable (3*Fintype.card ι) (Fintype.card ι+1) x (A i * P) (jointMod (d,e)*t)

def slice (upper : Bool) (A : ι → ℕ) (i j : ι) (P x : ℕ) (d e : ι → ℕ) (t : ℕ) : ℝ :=
  if allowed d e P t ∧ (if upper then ¬paid A d e i P x t else paid A d e i P x t)
  then error x (A i * modulus d e P t) (res A d e i j P t) else 0

def cell (h : Bool) (A : ι → ℕ) (l : (ι → ℕ) → ℝ) (i j : ι)
    (P T : ℕ) (R : RosserCut) (K x : ℕ) :=
  pairRows l i j P T R K (slice h A i j P x)

def block (h : Bool) (A : ι → ℕ) (l : (ι → ℕ) → ℝ) (i j : ι)
    (P T : ℕ) (R : RosserCut) (K L U : ℕ) :=
  cell h A l i j P T R K (A i*U+1) - cell h A l i j P T R K (A i*L)

omit [DecidableEq ι] in
lemma slices (A d e : ι → ℕ) (i j : ι) (P x t : ℕ) :
    slice false A i j P x d e t + slice true A i j P x d e t =
    if allowed d e P t then error x (A i*modulus d e P t) (res A d e i j P t) else 0 := by
  by_cases ok : allowed d e P t <;> by_cases z : paid A d e i P x t <;> simp [slice,ok,z]

theorem cell_split (A : ι → ℕ) (l : (ι → ℕ) → ℝ) (i j : ι)
    (P T : ℕ) (R : RosserCut) (K x : ℕ) :
    cell false A l i j P T R K x + cell true A l i j P T R K x =
    side false A l i j P T R K x + side true A l i j P T R K x := by
  unfold cell side pairRows rows
  simp only [← sum_add_distrib, ← mul_add, joined, slices]

theorem block_split (A : ι → ℕ) (l : (ι → ℕ) → ℝ) (i j : ι)
    (P T : ℕ) (R : RosserCut) (K L U : ℕ) :
    block false A l i j P T R K L U + block true A l i j P T R K L U =
    band false A l i j P T R K L U + band true A l i j P T R K L U := by
  unfold block band
  linarith only [cell_split A l i j P T R K (A i*U+1),cell_split A l i j P T R K (A i*L)]

def lower (A : ι → ℕ) (l : (ι → ℕ) → ℝ) (i j : ι)
    (P T : ℕ) (R : RosserCut) (K x : ℕ) : Batch (Quad ι) where
  rows := (marked T P i j ×ˢ marked T P i j ×ˢ Icc 1 ⌊R.D⌋₊ ×ˢ ({1} : Finset ℕ)).filter
    fun v => raw R v.2.2.1 ≠ 0 ∧ allowed v.1 v.2.1 P v.2.2.1 ∧
      paid A v.1 v.2.1 i P x v.2.2.1
  base := A i*P
  part := qpart
  residue v := res A v.1 v.2.1 i j P v.2.2.1
  x := x
  weight v := l v.1 * l v.2.1 * aggregate R K v.2.2.1

theorem identify (A : ι → ℕ) (l : (ι → ℕ) → ℝ) (i j : ι)
    (P T : ℕ) (R : RosserCut) (K x : ℕ) :
    signed (lower A l i j P T R K x) = cell false A l i j P T R K x := by
  unfold signed
  dsimp only [lower]
  rw [Finset.sum_filter]
  simp only [sum_product,sum_singleton,qpart,Nat.lcm_one_right,
    cell,pairRows,rows,slice,modulus,Nat.mul_assoc,Bool.false_eq_true,if_false]
  refine sum_congr rfl fun d _ => sum_congr rfl fun e _ => sum_congr rfl fun t _ => ?_
  by_cases ht : raw R t = 0
  · have e : aggregate R K t = 0 := by
      rw [recover,Scheme12ContractedRosser.coeff,show Chen.LinearSieve.rosserCoefficient
        R.P R.z true R.D t = 0 from ht,zero_mul]
    simp [ht,e]
  · simp only [ht,ne_eq,not_false_eq_true,true_and]
    split <;> simp

theorem info {v : Quad ι} (h : v ∈ (lower A l i j P T R K x).rows) :
    Active i j T P v := by
  rcases v with ⟨d,e,t,u⟩
  simp only [lower,mem_filter,mem_product,mem_singleton] at h
  obtain ⟨⟨hd,he,_,rfl⟩,ht,ok,_⟩ := h
  have sf := (modulus_specs (v:=(d,e)) (mem_filter.mp hd).1 (mem_filter.mp he).1 ok.1).1
  have st := Scheme12ContractedRosser.supported_squarefree R ht
  simp only [Active,qpart,Nat.lcm_one_right]
  exact ⟨hd,he,ok,(Nat.squarefree_mul ok.2.2.symm).mpr ⟨sf,st⟩⟩

theorem bounded {B : ℝ} (s : System A P) (ne : i ≠ j) (h2 : 2 < x)
    (hb : 0 ≤ B) (hl : ∀ d ∈ marked T P i j, |l d| ≤ B) (R : RosserCut) (K : ℕ) :
    Controlled (3*Fintype.card ι) (Fintype.card ι+1) (B^2) (lower A l i j P T R K x) := by
  refine ⟨h2,Nat.mul_pos (s.slope _) s.pos,sq_nonneg B,?_,?_⟩
  · intro v hv
    have fs := (info hv).2.2.2
    rcases v with ⟨d,e,t,u⟩
    simp only [lower,mem_filter,mem_product,mem_singleton] at hv
    obtain ⟨⟨hd,he,ht,rfl⟩,_,ok,lo⟩ := hv
    have r := match_row s ne hd he (mem_Icc.mp ht).1 ok
    refine ⟨fs,?_⟩
    simp only [lower,qpart,Nat.lcm_one_right,Nat.mul_assoc]
    exact ⟨by simpa only [paid,Nat.mul_assoc] using lo,r.1,r.2.1⟩
  · intro q
    let F := lower A l i j P T R K x
    let S := F.rows.filter (fun v => F.part v = q)
    have act (v) (hv : v ∈ S) : Active i j T P v := info (mem_filter.mp hv).1
    have mult : (S.card:ℝ) ≤ ((3*Fintype.card ι:ℕ):ℝ)^q.primeFactors.card := by
      exact_mod_cast multiplicity S act (fun v hv => (mem_filter.mp hv).2)
    refine le_trans (sum_le_card_nsmul _ _ (B^2) ?_) ?_
    · intro v hv
      have u := act v hv
      have hr : |aggregate R K v.2.2.1| ≤ 1 := by
        rw [recover]
        exact Scheme12ContractedRosser.coeff_bound _ (fun p =>
          ⟨(Scheme12WellFactorableCollapse.retain_bounds K p).1.le,
            (Scheme12WellFactorableCollapse.retain_bounds K p).2⟩) _
      simp only [lower,abs_mul]
      exact (mul_le_of_le_one_right (by positivity) hr).trans
        ((mul_le_mul (hl _ u.1) (hl _ u.2.1) (abs_nonneg _) hb).trans_eq (pow_two B).symm)
    · rw [nsmul_eq_mul,mul_comm]
      exact mul_le_mul_of_nonneg_left mult (sq_nonneg B)

end
end Erdos287.Scheme13LogRows
