import Erdos287.Scheme12FarAssembly
import Erdos287.Scheme13Supply
import Erdos287.Scheme14NineAnalytic

/-! Finite relative error budgets for arbitrary group sizes. The second
criterion uses a truncated product with a fixed number of columns.
Only the latter waits for a sufficiently large sampling window. -/
namespace Erdos287.Scheme14GeneralGroups
open Finset Filter Real Scheme5 Scheme11GroupLimits Scheme13Product Scheme13Window
open private controlled_of_localized from Erdos287.Scheme12Relative
noncomputable section

variable {G d m a : ℕ} {A : Fin G × Fin m → ℕ} {S : Finset ℕ} {w : ℕ → ℝ}
  {H X p g η τ α μ β b δ : ℝ}

def Pair (d : ℕ) (A : Fin G × Fin m → ℕ) (S : Finset ℕ) :=
  ∃ n ∈ S, ∃ u v : Fin G, u.val < v.val ∧ ValidDiff G d u v ∧
    (∃ i, Nat.Prime (A (u,i)*n+1)) ∧ ∃ j, Nat.Prime (A (v,j)*n+1)

theorem extract_pair (hd : 0 < d) (hg : 2*d ≤ G) (hm : 0 < μ)
    (margin : (d:ℝ)*G+d*β*μ < G*μ)
    (nn : ∀ n ∈ S, 0 ≤ w n) (h : ControlledMoments μ β S w (count A)) :
    Pair d A S := by
  obtain ⟨n,hn,u,v,uv,valid,i,j⟩ := pair_of_moment_surplus hd hg nn
    (moment_surplus_of_controlled (by omega) hm margin h)
  obtain ⟨i,hi⟩ := card_pos.mp i
  obtain ⟨j,hj⟩ := card_pos.mp j
  exact ⟨n,hn,u,v,uv,valid,⟨i,(mem_filter.mp hi).2⟩,j,(mem_filter.mp hj).2⟩

/-- Model error η and transfer error τ remain variable as G/d tends to four. -/
structure Budget (G m : ℕ) (X p g η τ α μ β : ℝ) : Prop where
  log_pos : 0 < X
  divisor : 0 < g
  fee : 0 ≤ τ
  room : 0 < 1-η-τ
  hit_pos : 0 ≤ α
  mean : μ ≤ (G:ℝ)*m*α
  single : (1+τ)*X*α*(1+η+τ)+τ ≤ (1-η)*(X*p)
  double : (1+η)*(X*p^2)/g+τ ≤ X*(β*α^2)*(1-η-τ)

/-- The three inequalities combine the principal terms with the error
terms before summation over the indices. -/
structure Models (A : Fin G × Fin m → ℕ) (S : Finset ℕ) (w : ℕ → ℝ)
    (H X p g η τ : ℝ) : Prop where
  scale : 0 < H
  mass : (1-η)*H-τ*H ≤ ∑ n ∈ S, w n ∧ (∑ n ∈ S, w n) ≤ (1+η)*H+τ*H
  single : ∀ u i, (1-η)*(X*p*H) ≤
    (1+τ)*X*(∑ n ∈ S, w n*(hit A n u i : ℝ))+τ*H
  double : ∀ u i j, i ≠ j →
    X*(∑ n ∈ S, w n*(hit A n u i : ℝ)*(hit A n u j : ℝ)) ≤
      (1+η)*(X*p^2*H)/g+τ*H

theorem controlled (hm : 0 < μ) (hb : 0 ≤ β)
    (q : Budget G m X p g η τ α μ β) (h : Models A S w H X p g η τ) :
    ControlledMoments μ β S w (count A) := by
  have lo : (1-η-τ)*H ≤ ∑ n ∈ S, w n := by linarith only [h.mass.1]
  have hi : (∑ n ∈ S, w n) ≤ (1+η+τ)*H := by linarith only [h.mass.2]
  have hp := h.scale
  have hx := q.log_pos
  have ht := q.fee
  refine controlled_of_localized (α:=α) hm hb ⟨(mul_pos q.room hp).trans_le lo,q.mean,?_,?_⟩
  · intro u i
    apply le_of_mul_le_mul_left _ (show 0 < (1+τ)*X by positivity)
    have ha := q.hit_pos
    linarith only [h.single u i,mul_le_mul_of_nonneg_right q.single hp.le,
      mul_le_mul_of_nonneg_left hi (show 0 ≤ (1+τ)*X*α by positivity)]
  · intro u i j ne
    apply le_of_mul_le_mul_left _ hx
    have t := mul_le_mul_of_nonneg_right q.double hp.le
    rw [add_mul,div_mul_eq_mul_div,mul_assoc (1+η) (X*p^2) H] at t
    linarith only [h.double u i j ne,t,
      mul_le_mul_of_nonneg_left lo (show 0 ≤ X*(β*α^2) by positivity)]

theorem finite_pair (hd : 0 < d) (hg : 2*d ≤ G) (hm : 0 < μ) (hb : 0 ≤ β)
    (margin : (d:ℝ)*G+d*β*μ < G*μ) (nn : ∀ n ∈ S, 0 ≤ w n)
    (q : Budget G m X p g η τ α μ β) (h : Models A S w H X p g η τ) :
    Pair d A S := extract_pair hd hg hm margin nn (controlled hm hb q h)

/-- At distribution level one half the logarithmic and retention tests
certify a fixed dimension, before the choice of slopes. -/
theorem truncated_pair (hd : 0 < d) (hg : 4*d < G) (mp : 0 < m)
    (ha : 0 < a) (hb : 0 < b) (hδ : 0 < δ) (hu : b+2*δ < 1/2)
    (hm : 0 < μ) (hβ : 0 < β) (margin : (d:ℝ)*G+d*β*μ < G*μ)
    (hl : 2 ≤ log (breadth (G*m) a))
    (first : μ < retained a * (δ * (log (breadth (G*m) a)-11/10)))
    (second : 2/b < β*(retained a)^2)
    (hpos : ∀ z, 0 < A z) (hinj : Function.Injective A) (s : Span) :
    ∀ᶠ N in atTop, Pair d A (win s N) := by
  have hk : 2 ≤ G*m := (show 2 ≤ G by omega).trans (Nat.le_mul_of_pos_right _ mp)
  have hw : 1 < breadth (G*m) a :=
    (log_pos_iff (by unfold breadth; positivity : 0 ≤ breadth (G*m) a)).mp (by linarith)
  have test := product_pass ha hk hl hδ hb hm hβ first second
  filter_upwards [Scheme13Supply.control hpos hinj hb hδ hu hm hβ.le hk hw test s] with N h
  obtain ⟨w,nn,c⟩ := h
  exact extract_pair hd (by omega) hm margin nn c


/-- The explicit box calibration also applies to other row counts
when the same total dimension and scalar margin are available. -/
theorem explicit_box {N : ℕ} {h W : ℝ}
    (grh : Scheme9Isolation.GRHPrimeDiscrepancyBound 1 (10^10))
    (hd : 0 < d) (hg : 4*d < G) (hk : 2 ≤ G*m)
    (margin : (d:ℝ)*G+d*(427/100)*42 < G*42)
    (shape : Scheme14NineADimensions.Shape (G*m) h W)
    (hn : Scheme12ExplicitFar.tower 240000 ≤ N)
    (hpos : ∀ z, 0 < A z) (hinj : Function.Injective A)
    (hbound : ∀ z, A z ≤ Scheme12ExplicitFar.tower 36000) :
    Pair d A (sampleWindow N) := by
  obtain ⟨w,nn,c⟩ := Scheme14NineAnalytic.control_shape grh hk shape hn hpos hinj hbound
  exact extract_pair hd (by omega) (by norm_num) margin nn c

end
end Erdos287.Scheme14GeneralGroups
