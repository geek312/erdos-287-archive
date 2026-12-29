import Erdos287.Scheme18SparseWindow
import Erdos287.Scheme18SparseClusters

namespace Erdos287.Scheme18Sparse
open Finset Scheme5 Scheme11GroupLimits Scheme14Retention
open scoped Classical
noncomputable section
set_option maxHeartbeats 950000
variable {G m d : ℕ} {T : Finset ℕ} {w : ℕ → ℝ}
    {A : Fin G × Fin m → ℕ} {μ β a C : ℝ}

variable {E : Finset (Edge G m)} {Δ : ℕ}

variable {b c H R : ℕ} {v : Fin G × Fin b → ℕ}

def slot (j : Fin c) (_ : Fin G) (i : Fin b) : Fin (c*b) := finProdFinEquiv (j,i)
def replicateSite (v : Fin G × Fin b → ℕ) (c R : ℕ) (i : Fin G × Fin (c*b)) : ℕ :=
  let p : Fin c × Fin b := finProdFinEquiv.symm i.2
  (R+p.1.val) * v (i.1,p.2)

theorem replicate_eval (j : Fin c) (i : Fin G × Fin b) :
    replicateSite v c R (liftSite slot j i) = (R+j.val)*v i := by
  simp [replicateSite,liftSite,slot]

theorem replicate_surj (u : Fin G × Fin (c*b)) :
    ∃ j : Fin c, ∃ i : Fin G × Fin b, liftSite slot j i = u := by
  obtain ⟨⟨j,i⟩,h⟩ := finProdFinEquiv.surjective u.2
  exact ⟨j,(u.1,i),Prod.ext rfl h⟩

theorem replicate_order (high : c*H ≤ R) (ub : ∀ i, v i ≤ H)
    (j k : Fin c) {i l : Fin G × Fin b} (lt : v i < v l) :
    replicateSite v c R (liftSite slot j i) < replicateSite v c R (liftSite slot k l) := by
  rw [replicate_eval,replicate_eval]
  have a : j.val * v i < R := by
    have hp := lt.trans_le (ub l)
    exact (Nat.mul_le_mul_left _ (ub i)).trans_lt
      ((Nat.mul_lt_mul_of_pos_right j.isLt (by omega : 0 < H)).trans_le high)
  have h := Nat.mul_le_mul_left R lt
  rw [Nat.mul_succ] at h
  rw [Nat.add_mul,Nat.add_mul]
  omega

theorem replicate_injective (high : c*H ≤ R) (ub : ∀ i, v i ≤ H)
    (pos : ∀ i, 0 < v i) (inj : Function.Injective v) :
    Function.Injective (replicateSite v c R) := by
  intro x y eq
  obtain ⟨j,i,rfl⟩ := replicate_surj x
  obtain ⟨k,l,rfl⟩ := replicate_surj y
  rcases lt_trichotomy (v i) (v l) with h|h|h
  · exact ((replicate_order high ub j k h).ne eq).elim
  · obtain rfl := inj h
    rw [replicate_eval,replicate_eval] at eq
    have hj := Nat.eq_of_mul_eq_mul_right (pos i) eq
    have jk : j = k := Fin.ext (Nat.add_left_cancel hj)
    rw [jk]
  · exact ((replicate_order high ub k j h).ne eq.symm).elim

theorem replicate_gap (j : Fin c) (e : Edge G b) :
    gap (replicateSite v c R) (liftEdge slot j e) = (R+j.val)*gap v e := by
  simp only [gap,liftEdge,replicate_eval,Nat.mul_sub]

theorem replicate_geometry (rp : 0 < R) (geom : geometric (candidates d G b) v) :
    geometric (clusterEdges d (slot (c:=c))) (replicateSite v c R) := by
  constructor
  · intro x
    obtain ⟨j,i,rfl⟩ := replicate_surj x
    rw [replicate_eval]
    exact Nat.mul_pos (by omega) (geom.1 i)
  intro x hx
  obtain ⟨j,_,hj⟩ := mem_biUnion.mp hx
  obtain ⟨e,he,rfl⟩ := mem_image.mp hj
  obtain ⟨lt,dv⟩ := geom.2 e he
  rw [replicate_gap]
  simp only [liftEdge,replicate_eval]
  exact ⟨Nat.mul_lt_mul_of_pos_left lt (by omega),Nat.mul_dvd_mul_left _ dv⟩

theorem replicate_spacing (large : 8000*c ≤ R)
    (base : ∀ e ∈ candidates d G b, 3*Δ ≤ gap v e ∧ gap v e ≤ 8*Δ) :
    Spaced (clusterEdges d (slot (c:=c))) (replicateSite v c R) (R*Δ) := by
  intro x hx
  obtain ⟨j,_,hj⟩ := mem_biUnion.mp hx
  obtain ⟨e,he,rfl⟩ := mem_image.mp hj
  rw [replicate_gap]
  obtain ⟨lo,hi⟩ := base e he
  have a := Nat.mul_le_mul_left (R+j.val) lo
  have b' := Nat.mul_le_mul_left (R+j.val) hi
  have z := Nat.mul_le_mul_right Δ (show 8000*j.val ≤ R by omega)
  rw [Nat.mul_left_comm _ 3,Nat.add_mul] at a
  rw [Nat.mul_left_comm _ 8,Nat.add_mul R _ Δ] at b'
  rw [Nat.mul_assoc] at z
  omega

/-- Dilation rather than another CRT step yields distinct sites with
linear height in the number of blocks, for a fixed prototype. -/
theorem replica_height (ub : ∀ i, v i ≤ H) (x : Fin G × Fin (c*b)) :
    replicateSite v c ((H+8000)*c) x ≤ ((H+8001)*H)*c := by
  obtain ⟨j,i,rfl⟩ := replicate_surj x
  rw [replicate_eval]
  have h : (H+8000)*c + j.val ≤ (H+8001)*c := by
    rw [Nat.add_mul,Nat.add_mul]
    omega
  exact (Nat.mul_le_mul h (ub i)).trans_eq (by ring)

end
end Erdos287.Scheme18Sparse

