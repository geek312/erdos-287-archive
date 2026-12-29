import Erdos287.Scheme18SparseDegree

namespace Erdos287.Scheme18Sparse
open Finset Scheme5 Scheme11GroupLimits Scheme14Retention
open scoped Classical
noncomputable section
set_option maxHeartbeats 950000
variable {G m d : ℕ} {T : Finset ℕ} {w : ℕ → ℝ}
    {A : Fin G × Fin m → ℕ} {μ β a C : ℝ}

variable {E : Finset (Edge G m)} {Δ : ℕ}

open private hit_cauchy hit_mass from Erdos287.Scheme14Retention
variable {c b : ℕ}

/-- Across clusters, Cauchy turns one *aggregate* block-local moment test
into a positive proportion of useful parameters within one fixed cluster. -/
theorem cluster_cauchy (S : Fin c → ℕ → Fin G → ℕ) (hc : 0 < c) (hg : 0 < G)
    (hw : ∀ n ∈ T, 0 ≤ w n)
    (hq : 0 < ∑ j, second T w (S j))
    (margin : (c:ℝ) * ((d:ℝ)+G*a) * (∑ n ∈ T, w n) * (∑ j, second T w (S j))
      ≤ (∑ j, first T w (S j)) ^ 2) :
    ∃ j : Fin c, a * (∑ n ∈ T, w n) ≤ ∑ n ∈ useful d T (S j), w n := by
  let _ := Fin.pos_iff_nonempty.mp hc
  let R (j : Fin c) := ∑ n ∈ T, w n * ((active (S j n)).card : ℝ)
  let U (j : Fin c) := ∑ n ∈ useful d T (S j), w n
  obtain ⟨j,_,top⟩ := exists_max_image univ U univ_nonempty
  have cs : (∑ j, first T w (S j)) ^ 2 ≤ (∑ j, R j) * ∑ j, second T w (S j) :=
    sum_sq_le_sum_mul_sum_of_sq_le_mul univ
      (fun j _ => sum_nonneg fun n hn => mul_nonneg (hw n hn) (Nat.cast_nonneg _))
      (fun j _ => sum_nonneg fun n hn => mul_nonneg (hw n hn) (Nat.cast_nonneg _))
      (fun j _ => hit_cauchy hw)
  have up : (∑ j, R j) ≤ c * (d * (∑ n ∈ T, w n) + G * U j) := by
    have tmp := sum_le_sum (s:=univ) (fun i hi =>
      (show R i ≤ (d:ℝ) * (∑ n ∈ T, w n) + G * U j from
        (hit_mass (S:=S i) (d:=d) hw).trans (add_le_add_right
          (mul_le_mul_of_nonneg_left (top i hi) (Nat.cast_nonneg G)) _)))
    simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using tmp
  have raw := (le_of_mul_le_mul_right (margin.trans cs) hq).trans up
  refine ⟨j,?_⟩
  change a * (∑ n ∈ T, w n) ≤ U j
  apply le_of_mul_le_mul_left _ (show 0 < (c:ℝ)*G by positivity)
  linarith only [raw]

def liftSite (ι : Fin c → Fin G → Fin b → Fin m) (j : Fin c) (i : Fin G × Fin b) :=
  (i.1, ι j i.1 i.2)
def liftEdge (ι : Fin c → Fin G → Fin b → Fin m) (j : Fin c) (e : Edge G b) :=
  (liftSite ι j e.1,liftSite ι j e.2)
def clusterEdges (d : ℕ) (ι : Fin c → Fin G → Fin b → Fin m) : Finset (Edge G m) :=
  univ.biUnion fun j => (candidates d G b).image (liftEdge ι j)

theorem cluster_cost (d : ℕ) (ι : Fin c → Fin G → Fin b → Fin m) :
    (clusterEdges d ι).card ≤ c * (candidates d G b).card := by
  apply card_biUnion_le.trans
  simpa using sum_le_sum (s:=univ)
    (fun i _ => card_image_le (s:=candidates d G b) (f:=liftEdge ι i))

/-- One global edge works on many trials. The counting loss uses the size
of a local block rather than that of the global union. -/
theorem cluster_quantity (ι : Fin c → Fin G → Fin b → Fin m)
    (hd : 0 < d) (hg : 2*d ≤ G) (hc : 0 < c)
    (hw : ∀ n ∈ T, 0 ≤ w n) (hp : 0 < ∑ n ∈ T, w n) (ap : 0 < a)
    (hq : 0 < ∑ j, second T w (count (A ∘ liftSite ι j)))
    (margin : (c:ℝ) * ((d:ℝ)+G*a) * (∑ n ∈ T, w n) *
      (∑ j, second T w (count (A ∘ liftSite ι j)))
        ≤ (∑ j, first T w (count (A ∘ liftSite ι j))) ^ 2)
    {M Z : ℝ} (mp : 0 < M)
    (squares : M * (∑ n ∈ T, w n ^ 2) ≤ Z * (∑ n ∈ T, w n)^2) :
    ∃ e ∈ clusterEdges d ι, ∃ U : Finset ℕ, U ⊆ T ∧ (∀ n ∈ U, primePair A e n) ∧
      (a / (candidates d G b).card)^2 * M ≤ Z * U.card := by
  obtain ⟨j,hj⟩ := cluster_cauchy (fun j => count (A ∘ liftSite ι j))
    hc (by omega) hw hq margin
  obtain ⟨e,he,U,us,pairs,cu⟩ := sparse_quantity (A:=A ∘ liftSite ι j) hd hg hw
    (Subset.refl _) hp ap (by simpa using hj) mp squares
  refine ⟨liftEdge ι j e,mem_biUnion.mpr ⟨j,mem_univ _,mem_image_of_mem _ he⟩,U,us,pairs,cu⟩

end
end Erdos287.Scheme18Sparse

