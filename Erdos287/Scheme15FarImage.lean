import Erdos287.Scheme15FarGeometry

/-! The selected pair of indices is fixed across all parameters.
The map to the smaller member of each forbidden pair is injective. -/
namespace Erdos287.Scheme15Far
open Finset Real Scheme5 Scheme12ExplicitFar Scheme14 Scheme15
open private grid_pair from Erdos287.Scheme12ExplicitFar
noncomputable section
set_option maxHeartbeats 1400000

variable {d m X Y N₀ : ℕ}

theorem image (F : Layout d m) (big : onset F N₀ ≤ X)
    (lo : 2*X ≤ Y) (hd : 2 ≤ d) (l : 369*((d+3)*X) ≤ 1000*Y)
    (u : 74*Y ≤ 100*(d*X)) {g h : Fin 5} (gh : g.val < h.val) (i j : Fin m)
    (T : Finset ℕ) (sub : T ⊆ sampleWindow (sample F (min Y (d*X)) 2))
    (hits : ∀ n ∈ T, Nat.Prime (F.slope g i*n+1) ∧ Nat.Prime (F.slope h j*n+1)) :
    ∃ M : ℕ, (M = X ∨ M = Y) ∧ ∃ k : ℕ, 0 < k ∧ ∃ Z : Finset ℕ, Z.card = T.card ∧
      ∀ z ∈ Z, (M:ℝ)/exp 1 < z ∧ z < M ∧ Scheme14.Pair F.D Y k z := by
  obtain ⟨xv,yv,M,choice,xm,_,mx,mult⟩ := choose_scale lo hd l u (distances hd gh)
  obtain ⟨k,s,hk,ka,kb,a,b⟩ := grid_pair hd F gh i j
  have sp : 0 < s := Nat.pos_of_mul_pos_left (show 0 < (pos d h-pos d g)*s by
    have := F.scale_pos; omega)
  have kp : 0 < k := Nat.pos_of_mul_pos_right (ka.symm ▸ sp : 0 < k*F.slope g i)
  let f (n : ℕ) := s*n+k
  have inj : Function.Injective f := fun _ _ eq => Nat.eq_of_mul_eq_mul_left sp
    (Nat.add_right_cancel eq)
  refine ⟨M,choice,k,kp,T.image f,card_image_of_injective T inj,?_⟩
  intro z hz
  obtain ⟨n,mem,rfl⟩ := mem_image.mp hz
  obtain ⟨low,high,yn⟩ := position F big xv yv xm mx mult hk a b (sub mem)
  have large (r : Fin 5) (t : Fin m) :
      Y < F.D*(F.slope r t*n+1) :=
    site_large (F.site_bound r t).2 (F.site_dvd r t) F.step_pos yn
  have bound : F.D * BThreshold F.D ≤ Y := by unfold onset at big;omega
  obtain ⟨p,q⟩ := hits n mem
  refine ⟨low,high,_,_,p,q,?_,?_,large g i,large h j,
    site_threshold p.pos (large g i) bound,site_threshold q.pos (large h j) bound⟩
  · dsimp only [f]; rw [Nat.mul_add,← Nat.mul_assoc,ka,Nat.mul_one]
  · dsimp only [f]; rw [Nat.mul_add,← Nat.mul_assoc,kb,Nat.mul_one,Nat.add_assoc]

theorem selection (lo : 2*X ≤ Y) (hi : Y ≤ 104*X) :
    ∃ d, selected d ∧ 2 ≤ d ∧ 369*((d+3)*X) ≤ 1000*Y ∧ 74*Y ≤ 100*(d*X) := by
  by_cases h : Y ≤ 100*X
  · obtain ⟨d,hd,l,u⟩ := cover lo h
    exact ⟨d,hd,by unfold selected at hd;omega,l,u⟩
  exact ⟨77,Or.inr (Or.inr (Or.inr (Or.inr rfl))),by decide,by omega,by omega⟩

theorem sample_comparison (F : Layout d m) (big : onset F N₀ ≤ X)
    (lo : 2*X ≤ Y) (hi : Y ≤ 104*X) (hd : 2 ≤ d) (u : 74*Y ≤ 100*(d*X)) :
    let N := sample F (min Y (d*X)) 2
    N₀ ≤ N ∧ Y ≤ F.U*N ∧ N ≤ X^2 := by
  let V := min Y (d*X)
  let N := sample F V 2
  have dx := Nat.mul_le_mul_right X hd
  have xv : X ≤ V := by dsimp [V]; omega
  have yv : 74*Y ≤ 100*V := by dsimp [V]; omega
  obtain ⟨hn,_,f⟩ := sample_control F big xv (t:=2) le_rfl
  obtain ⟨_,l,b⟩ := f N (mem_Icc.mpr ⟨le_rfl,by omega⟩)
  have large : 10000*(F.D+F.U+1) ≤ X := by unfold onset at big;omega
  change N₀ ≤ N ∧ Y ≤ F.U*N ∧ N ≤ X^2
  refine ⟨hn,by omega,?_⟩
  have le := Nat.le_mul_of_pos_left N F.scale_pos
  have vy : V ≤ Y := min_le_left _ _
  have cap := Nat.mul_le_mul_right X (by omega : 208 ≤ X)
  rw [pow_two]
  omega

end
end Erdos287.Scheme15Far
