import Erdos287.Scheme15FarLayout
import Erdos287.Scheme15SingleSiteCofactor
import Erdos287.Scheme14NearQuantity

/-! The two types of distance in a sparse layout select one scale for
all parameters with hits at the same two sites. -/
namespace Erdos287.Scheme15Far
open Finset Real Scheme5 Scheme12ExplicitFar Scheme14 Scheme15
open private grid_pair from Erdos287.Scheme12ExplicitFar
noncomputable section
set_option maxHeartbeats 1200000

variable {d m X Y N₀ V : ℕ}

def onset (F : Layout d m) (N₀ : ℕ) :=
  10000*(F.D + F.U + 1) + F.U * (N₀ + BThreshold F.D + 1) + F.D * BThreshold F.D

theorem sample_control (F : Layout d m) {N₀ X Y t : ℕ}
    (big : onset F N₀ ≤ X) (xy : X ≤ Y) (ht : 2 ≤ t) :
    N₀ ≤ sample F Y t ∧ BThreshold F.D < sample F Y t ∧
    ∀ n ∈ sampleWindow (sample F Y t), Y < F.U*n ∧
      999*(t*Y) ≤ 1000*(F.U*n) + 1000*F.U ∧ 10000*(F.U*n) ≤ 9992*(t*Y) := by
  have hu := F.scale_pos
  have yy := Nat.mul_le_mul_right Y ht
  unfold onset at big
  let N := sample F Y t
  have low : 999*(t*Y) < 1000*(F.U*N) + 1000*F.U := by
    have a := Nat.lt_mul_div_succ (999*(t*Y)) (show 0<1000*F.U by positivity)
    dsimp [N,sample]
    rw [Nat.mul_succ, Nat.mul_assoc] at a
    exact a
  have high : 1000*(F.U*N) ≤ 999*(t*Y) := by
    dsimp [N,sample];rw [← Nat.mul_assoc]
    exact Nat.mul_div_le _ _
  have big' : F.U*(N₀ + BThreshold F.D + 1) ≤ F.U*N := by omega
  have large := Nat.le_of_mul_le_mul_left big' hu
  change N₀ ≤ N ∧ BThreshold F.D < N ∧ ∀ n ∈ sampleWindow N, _
  refine ⟨by omega, by omega, ?_⟩
  intro n hn
  obtain ⟨nl,nr⟩ := mem_Icc.mp hn
  have hn' : 10000*n ≤ 10001*N := by omega
  have nl' := Nat.mul_le_mul_left F.U nl
  have nr' := Nat.mul_le_mul_left F.U hn'
  rw [Nat.mul_left_comm, Nat.mul_left_comm F.U 10001] at nr'
  omega


theorem locate {x z M : ℕ} (mp : 0 < M) (xp : 0 < x)
    (lower : 998*(2*V) ≤ 1000*(x*z))
    (mult : 369*(x*M) ≤ 2000*V) : (M:ℝ)/exp 1 < z := by
  have r : 36790*M ≤ 100000*z := by
    apply Nat.le_of_mul_le_mul_left _ xp
    rw [Nat.mul_left_comm, Nat.mul_left_comm x 100000]
    omega
  have q : 36790*(M:ℝ) ≤ 100000*z := by exact_mod_cast r
  have mpos : 0 < (M:ℝ) := Nat.cast_pos.mpr mp
  have pos : 0 < (z:ℝ) := by linarith only [q,mpos]
  rw [div_lt_iff₀ (exp_pos 1)]
  linarith only [q,mul_lt_mul_of_pos_left exp_one_gt_d9 pos,pos]

theorem choose_scale {x : ℕ} (lo : 2*X ≤ Y) (hd : 2 ≤ d)
    (l : 369*((d+3)*X) ≤ 1000*Y) (u : 74*Y ≤ 100*(d*X))
    (distance : (2 ≤ x ∧ x ≤ 4) ∨ (2*d ≤ x ∧ x ≤ 2*(d+3))) :
    let V := min Y (d*X)
    X ≤ V ∧ 74*Y ≤ 100*V ∧ ∃ M : ℕ, (M = X ∨ M = Y) ∧
      X ≤ M ∧ M ≤ Y ∧ 2*V ≤ x*M ∧ 369*(x*M) ≤ 2000*V := by
  let V := min Y (d*X)
  have dx := Nat.mul_le_mul_right X hd
  have xv : X ≤ V := by dsimp [V]; omega
  have yv : 74*Y ≤ 100*V := by dsimp [V]; omega
  have dv : 369*((d+3)*X) ≤ 1000*V := by
    dsimp [V]; rw [Nat.add_mul] at l ⊢; omega
  refine ⟨xv,yv,?_⟩
  rcases distance with inner | cross
  · have v := Nat.mul_le_mul_right Y inner.2
    refine ⟨Y,Or.inr rfl,by omega,le_rfl,?_,?_⟩
    · exact (Nat.mul_le_mul_left 2 (min_le_left Y (d*X))).trans (Nat.mul_le_mul_right Y inner.1)
    · omega
  · have top : 2*V ≤ (2*d)*X := by
      rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (min_le_right _ _)
    have xmax : x*X ≤ 2*((d+3)*X) := by
      rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right X cross.2
    exact ⟨X,Or.inl rfl,le_rfl,by omega,top.trans (Nat.mul_le_mul_right X cross.1),by omega⟩

theorem position {x k n s M : ℕ} (F : Layout d m) (big : onset F N₀ ≤ X)
    (xv : X ≤ V) (yv : 74*Y ≤ 100*V) (xm : X ≤ M)
    (mx : 2*V ≤ x*M) (mult : 369*(x*M) ≤ 2000*V)
    (hk : k ≤ F.D) (l : 9999 * (x*s) ≤ 10000 * F.U)
    (u : 10000 * F.U ≤ 10001 * (x*s)) (hn : n ∈ sampleWindow (sample F V 2)) :
    (M:ℝ)/exp 1 < (s*n+k : ℕ) ∧ s*n+k < M ∧ Y < F.U*n := by
  obtain ⟨_,_,box⟩ := sample_control F big xv (t:=2) (by decide)
  obtain ⟨size,low,high⟩ := box n hn
  have l' := Nat.mul_le_mul_right n l
  have u' := Nat.mul_le_mul_right n u
  rw [Nat.mul_assoc,Nat.mul_assoc x,Nat.mul_assoc 10000] at l'
  rw [Nat.mul_assoc,Nat.mul_assoc 10001,Nat.mul_assoc x] at u'
  have large : 10000*(F.D+F.U+1) ≤ X := by unfold onset at big;omega
  have xp : 0 < x := Nat.pos_of_mul_pos_right (show 0 < x*s by
    have := F.scale_pos; omega)
  refine ⟨locate (by omega) xp ?_ mult,?_,by omega⟩
  · have ge := Nat.mul_le_mul_left x (Nat.le_add_right (s*n) k)
    omega
  · have v := Nat.mul_le_mul_left x (show 10000*k ≤ M by omega)
    rw [Nat.mul_left_comm] at v
    apply Nat.lt_of_mul_lt_mul_left (a:=x)
    rw [Nat.mul_add]
    omega

end
end Erdos287.Scheme15Far
