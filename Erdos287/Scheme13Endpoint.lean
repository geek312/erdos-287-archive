import Erdos287.Scheme11WeightedRows
import Mathlib

/-! A finite family of arithmetic rows at a common endpoint.
The expansion sent to weighted_dispersion preserves all residues and signs. -/
namespace Erdos287.Scheme13Endpoint
open Finset Filter Topology Real Scheme10Far Scheme10Sieve Scheme11Weights
open scoped Classical
noncomputable section

variable {σ : Type*} [Nonempty σ]

structure Batch (σ : Type*) where
  rows : Finset σ
  base : ℕ
  part : σ → ℕ
  residue : σ → ℕ
  x : ℕ
  weight : σ → ℝ

def error (x q r : ℕ) : ℝ :=
  (x.primeCountingMod q r : ℝ) - (x.primeCounting:ℝ) / q.totient

def signed (F : Batch σ) :=
  ∑ t ∈ F.rows, F.weight t * error F.x (F.base*F.part t) (F.residue t)

def encode (e : σ ↪ ℕ) (F : Batch σ) : Expansion where
  rows := F.rows.image e
  coef := F.weight ∘ Function.invFun e
  modulus n := F.base * F.part (Function.invFun e n)
  residue := F.residue ∘ Function.invFun e
  bound _ := F.x

structure Bounded (k : ℕ) (B : ℝ) (F : Batch σ) : Prop where
  bound : 2 < F.x ∧ 2 ≤ log F.x
  pos : 0 < F.base
  amp : 0 ≤ B
  row : ∀ t ∈ F.rows, Squarefree (F.part t) ∧
    F.base * F.part t ≤ ⌊(F.x:ℝ)^(49/100:ℝ)⌋₊ ∧
    F.residue t < F.base * F.part t ∧ (F.residue t).Coprime (F.base * F.part t)
  cost : ∀ q, ∑ t ∈ F.rows.filter (fun t => F.part t = q), |F.weight t| ≤
      B * (k:ℝ)^q.primeFactors.card

variable {k : ℕ} {B : ℝ} {F : Batch σ}

theorem back (e : σ ↪ ℕ) (t : σ) : Function.invFun e (e t) = t :=
  Function.leftInverse_invFun e.injective t

theorem Bounded.profile (h : Bounded k B F) (e : σ ↪ ℕ) :
    Nonempty (Profile (49/100) k (encode e F) (fun _ => B)) := by
  refine ⟨⟨fun _ => F.base,F.part ∘ Function.invFun e,?_,?_,?_,?_⟩⟩
  · intro t ht
    obtain ⟨s,hs,rfl⟩ := mem_image.mp ht
    have r := (h.row s hs).2.2
    simp only [encode,Function.comp_apply,back]
    exact ⟨Nat.zero_le _,Nat.zero_lt_of_lt r.1,r⟩
  · intro x hx
    obtain ⟨t,_,rfl⟩ := mem_image.mp hx
    exact ⟨h.bound.1,h.bound.2,h.pos,h.amp⟩
  · intro t ht
    obtain ⟨s,hs,rfl⟩ := mem_image.mp ht
    have m := h.row s hs
    simp only [encode,Function.comp_apply,back]
    have xx : 1 ≤ (F.x:ℝ) := by exact_mod_cast le_trans (by decide : 1 ≤ 2) h.bound.1.le
    have hr := (Real.rpow_le_rpow_of_exponent_le xx
      (by norm_num : (49/100:ℝ) ≤ 1)).trans_eq (Real.rpow_one _)
    exact ⟨trivial,m.1,m.2.1,m.2.1.trans (by simpa using Nat.floor_mono hr)⟩
  · intro x q
    apply le_trans _ (h.cost q)
    rw [Finset.sum_filter,Finset.sum_filter,Finset.sum_filter]
    simp only [encode,Function.comp_apply]
    rw [Finset.sum_image e.injective.injOn]
    refine sum_le_sum fun t _ => ?_
    by_cases hq : F.part t = q <;> by_cases hx : F.x = x <;> simp [back,hq,hx]

theorem Bounded.transfer (h : Bounded k B F) (e : σ ↪ ℕ) :
    (encode e F).eval primeWeight - main (encode e F) = signed F := by
  rw [Scheme10Signed.row_sum]
  unfold signed
  change (∑ t ∈ F.rows.image e, _) = _
  rw [sum_image e.injective.injOn]
  refine sum_congr rfl fun t ht => ?_
  obtain ⟨hr,hc⟩ := (h.row t ht).2.2
  simp only [Scheme10Signed.row,encode,Function.comp_apply,back,error,
    Scheme10Signed.prime_count_row hr hc,ZMod.coe_unitOfCoprime]

theorem Bounded.budget (h : Bounded k B F) (e : σ ↪ ℕ) (a : ℕ) :
    0 ≤ charge (encode e F) (fun _ => B) a ∧
    charge (encode e F) (fun _ => B) a ≤ B*(F.x/(log F.x)^a) := by
  have n := h.amp
  have l : 0 ≤ log F.x := by linarith [h.bound.2]
  have p : 0 ≤ B*(F.x/(log F.x)^a) := by positivity
  by_cases he : F.rows.Nonempty
  · have hi : (encode e F).rows.image (encode e F).bound = {F.x} := by
      ext x
      rw [mem_image,mem_singleton]
      exact ⟨fun ⟨_,_,hx⟩ => hx.symm, fun hx => by
        obtain ⟨t,ht⟩ := he
        exact ⟨e t,mem_image_of_mem _ ht,hx.symm⟩⟩
    rw [charge,hi, sum_singleton]
    exact ⟨p,le_rfl⟩
  · simp [charge,encode,not_nonempty_iff_eq_empty.mp he,p]


/-- Transfer the sequence formulation to a possibly non-first-countable
filter. A failure at fixed tolerance gives a sequence with vanishing cost. -/
theorem dispersion {α : Type*} {l : Filter α} {F : α → Batch σ} {B H : α → ℝ} {a : ℕ}
    (e : σ ↪ ℕ) (data : ∀ᶠ i in l, 0 < H i ∧ Bounded k (B i) (F i))
    (cost : Tendsto (fun i => B i * ((F i).x / (log (F i).x)^a) / H i) l (𝓝 0)) :
    Tendsto (fun i => signed (F i) / H i) l (𝓝 0) := by
  have budget : Tendsto (fun i => charge (encode e (F i)) (fun _ => B i) a / H i)
      l (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ cost
    · exact data.mono fun i hi => div_nonneg (hi.2.budget e a).1 hi.1.le
    · exact data.mono fun i hi => div_le_div_of_nonneg_right (hi.2.budget e a).2 hi.1.le
  rw [Metric.tendsto_nhds]
  intro ε he
  by_contra bad
  have seq (n : ℕ) : ∃ i, (0 < H i ∧ Bounded k (B i) (F i)) ∧
      dist (charge (encode e (F i)) (fun _ => B i) a/H i) 0 < 1/((n:ℝ)+1) ∧
      ¬dist (signed (F i)/H i) 0 < ε := by
    by_contra! no
    apply bad
    filter_upwards [data,(Metric.tendsto_nhds.mp budget) _ (by positivity :
      0 < 1/((n:ℝ)+1))] with i hi hm
    exact no i hi hm
  choose u hu using seq
  have lim : Tendsto (fun n => charge (encode e (F (u n))) (fun _ => B (u n)) a / H (u n))
      atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro δ hd
    filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually
      (gt_mem_nhds hd)] with n hn using lt_trans (hu n).2.1 hn
  have h := weighted_dispersion (T:=fun n => encode e (F (u n))) (H:=fun n => H (u n))
    (V:=fun n _ => B (u n)) (a:=a) (k:=k) (by norm_num : (49:ℝ)/100 < 1/2)
    (Eventually.of_forall fun n => ⟨(hu n).1.1,(hu n).1.2.profile e⟩) lim
  unfold SignedDispersionInput at h
  obtain ⟨n,hn⟩ := (Metric.tendsto_nhds.mp h ε he).exists
  rw [(hu n).1.2.transfer e] at hn
  exact (hu n).2.2 hn


end
end Erdos287.Scheme13Endpoint
