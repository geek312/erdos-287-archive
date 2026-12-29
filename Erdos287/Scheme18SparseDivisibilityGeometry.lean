import Erdos287.Scheme18SparseReplicas
import Erdos287.Scheme18SparseObstruction

/-! Divisibility only along selected edges. Quantitative extraction needs
a bound on weighted defects or a moment estimate within the blocks. -/

namespace Erdos287.Scheme18Sparse
open Finset Scheme5 Scheme11GroupLimits Scheme14Retention
open scoped Classical
noncomputable section
set_option maxHeartbeats 950000
variable {G m d : ℕ} {T : Finset ℕ} {w : ℕ → ℝ}
    {A : Fin G × Fin m → ℕ} {μ β a C : ℝ}

variable {E : Finset (Edge G m)} {Δ : ℕ}

open Scheme7
variable {N U M c b H : ℕ} {v : Fin G × Fin m → ℕ}

theorem linear_replication {x : Fin G × Fin b → ℕ}
    (hc : 0 < c) (inj : Function.Injective x) (ub : ∀ i, x i ≤ H)
    (geom : geometric (candidates d G b) x)
    (base : ∀ e ∈ candidates d G b, 3*Δ ≤ gap x e ∧ gap x e ≤ 8*Δ) :
    ∃ y : Fin G × Fin (c*b) → ℕ, Function.Injective y ∧
      (∀ i, y i ≤ ((H+8001)*H)*c) ∧
      geometric (clusterEdges d slot) y ∧ Spaced (clusterEdges d slot) y (((H+8000)*c)*Δ) ∧
      (clusterEdges d (slot (G:=G) (c:=c) (b:=b))).card ≤ c * (candidates d G b).card := by
  have big : 8000*c ≤ (H+8000)*c := Nat.mul_le_mul_right _ (by omega)
  have big' : c*H ≤ (H+8000)*c := by rw [Nat.mul_comm c]; exact Nat.mul_le_mul_right _ (by omega)
  refine ⟨replicateSite x c ((H+8000)*c),replicate_injective big' ub geom.1 inj,
    replica_height ub,replicate_geometry (by positivity) geom,replicate_spacing big base,
    cluster_cost d _⟩

def prototype (i : Fin 3 × Fin 1) := 6+3*i.1.val

/-- Three groups, c sites per group, at most 3c edges, linear site height. -/
theorem triangle_replicas (hc : 0 < c) :
    ∃ y : Fin 3 × Fin (c*1) → ℕ, Function.Injective y ∧
      (∀ i, y i ≤ 96156*c) ∧
      geometric (clusterEdges 1 (slot (c:=c) (b:=1))) y ∧
      Spaced (clusterEdges 1 (slot (c:=c) (b:=1))) y (8012*c) ∧
      (clusterEdges 1 (slot (G:=3) (c:=c) (b:=1))).card ≤ 3*c := by
  have inj : Function.Injective prototype := by
    intro i j h
    unfold prototype at h
    exact Prod.ext (by omega) (Subsingleton.elim _ _)
  have ub : ∀ i, prototype i ≤ 12 := by intro i; unfold prototype; omega
  have geom : geometric (candidates 1 3 1) prototype := by
    constructor
    · intro i; unfold prototype; omega
    rintro ⟨⟨g,i⟩,h,j⟩ he
    have lt : g.val < h.val := (mem_filter.mp he).2.1
    have t : ∀ r s : Fin 3, r.val < s.val → 6+3*r.val < 6+3*s.val ∧
        (6+3*s.val)-(6+3*r.val) ∣ 6+3*r.val := by decide
    exact t g h lt
  have space : ∀ e ∈ candidates 1 3 1, 3*1 ≤ gap prototype e ∧ gap prototype e ≤ 8*1 := by
    intro e he
    have lt := (mem_filter.mp he).2.1
    unfold gap prototype
    omega
  have card : (candidates 1 3 1).card = 3 := by
    let F := (univ.filter (fun e : Edge 3 1 =>
      e.1.1.val < e.2.1.val ∧ 1 ≤ Nat.dist e.1.1.val e.2.1.val ∧
      Nat.dist e.1.1.val e.2.1.val ≤ 3-1))
    have hh : candidates 1 3 1 = F := by
      ext e
      simp [candidates,F,eligible,ValidDiff]
    rw [hh]
    decide
  simpa only [card,Nat.mul_one,Nat.mul_comm c 3] using linear_replication hc inj ub geom space

/-- Aggregate block moments and the two geometric inequalities suffice.
The analytic moment margin is an explicit input. -/
theorem cluster_exclusion (ι : Fin c → Fin G → Fin b → Fin m)
    (hd : 0 < d) (hg : 2*d ≤ G) (hc : 0 < c)
    (geom : geometric (clusterEdges d ι) v) (up : 0 < U)
    (multiple : ∀ i, v i ∣ U*(3*Δ)) (step : 0 < Δ) (space : Spaced (clusterEdges d ι) v Δ)
    (ht : BThreshold (3*U) < N) (window : T ⊆ elevenWindow N)
    (hw : ∀ n ∈ T, 0 ≤ w n) (hp : 0 < ∑ n ∈ T, w n) (ap : 0 < a)
    (hq : 0 < ∑ j, second T w (count (slopes v (U*(3*Δ)) ∘ liftSite ι j)))
    (margin : (c:ℝ) * ((d:ℝ)+G*a) * (∑ n ∈ T, w n) *
      (∑ j, second T w (count (slopes v (U*(3*Δ)) ∘ liftSite ι j)))
        ≤ (∑ j, first T w (count (slopes v (U*(3*Δ)) ∘ liftSite ι j))) ^ 2)
    (hlo : 101 * (U*N) ≤ 100 * M) (hhi : 1000 * M ≤ 1014 * (U*N)) :
    ¬ ExceptionalMax M := by
  let B := slopes v (U*(3*Δ))
  obtain ⟨j,hj⟩ := cluster_cauchy (fun j => count (B ∘ liftSite ι j))
    hc (by omega) hw hq margin
  obtain ⟨e,he,scorebound⟩ := sparse_popular (A:=B ∘ liftSite ι j) hd hg hw
    (Subset.refl _) hp ap (by simpa using hj)
  have ne : (T.filter (primePair (B ∘ liftSite ι j) e)).Nonempty := by
    by_contra! empty
    unfold score at scorebound
    rw [empty,sum_empty,mul_zero] at scorebound
    exact (mul_pos ap hp).not_ge scorebound
  obtain ⟨n,hn⟩ := ne
  obtain ⟨tn,p⟩ := mem_filter.mp hn
  have edge : liftEdge ι j e ∈ clusterEdges d ι :=
    mem_biUnion.mpr ⟨j,mem_univ _,mem_image_of_mem _ he⟩
  exact sparse_excludes_max geom up multiple step space ht (window tn) edge p hlo hhi

end
end Erdos287.Scheme18Sparse

