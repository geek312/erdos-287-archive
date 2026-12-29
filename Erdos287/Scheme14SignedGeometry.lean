import Erdos287.Scheme14SignedGeometryRows

/-! The two signed tests have different windows and tolerances.
The support bound for each coefficient k in the consecutive pair
is k < s, independently of the height of the sites. -/
namespace Erdos287.Scheme14
open Finset Filter Real Erdos287GapTheory Scheme5 Scheme7 Scheme13Window
open Scheme13ContractedBridge
noncomputable section
set_option maxHeartbeats 1700000

variable {m q U Δ s k M N n : ℕ}

theorem signed_scale11 (hd : 0 < Δ) (lo : 2999*Δ ≤ 1000*q)
    (hi : 1000*q ≤ 8001*Δ) (eq : q*s = U*(3*Δ)) :
    3000*U ≤ 8001*s ∧ 2999*s ≤ 3000*U := by
  have h := Nat.mul_le_mul_right s lo
  have g := Nat.mul_le_mul_right s hi
  rw [mul_assoc, mul_assoc 1000, eq, mul_left_comm U, mul_comm U Δ] at h
  rw [mul_assoc, eq, mul_left_comm U, mul_comm U Δ, mul_assoc 8001] at g
  constructor
  · apply Nat.le_of_mul_le_mul_left _ hd
    rw [mul_left_comm, mul_left_comm Δ 8001]
    omega
  · apply Nat.le_of_mul_le_mul_left _ hd
    rw [mul_left_comm, mul_left_comm Δ 3000]
    omega

theorem signed_scale26 (hd : 0 < Δ) (lo : 69993*Δ ≤ 10000*q)
    (hi : 10000*q ≤ 190019*Δ) (eq : q*s = U*(7*Δ)) :
    3683*U ≤ 10000*s ∧ 9999*s ≤ 10000*U := by
  have h := Nat.mul_le_mul_right s lo
  have g := Nat.mul_le_mul_right s hi
  rw [mul_assoc, mul_assoc 10000, eq, mul_left_comm U, mul_comm U Δ] at h
  rw [mul_assoc, eq, mul_left_comm U, mul_comm U Δ, mul_assoc 190019] at g
  constructor
  · apply Nat.le_of_mul_le_mul_left _ hd
    rw [mul_left_comm, mul_left_comm Δ 10000]
    omega
  · apply Nat.le_of_mul_le_mul_left _ hd
    rw [mul_left_comm, mul_left_comm Δ 10000]
    omega

theorem signed_window11 (hN : 10000 ≤ N) (hn : N ≤ n)
    (hs : 3000*U ≤ 8001*s ∧ 2999*s ≤ 3000*U)
    (hk : k < s) (hw : 200*n ≤ 201*N) (hm : 10100*(U*N) ≤ 10000*M)
    (hm' : 10000*M ≤ 10104*(U*N)) :
    36790*M ≤ 100000*(s*n+k) ∧ s*n+k < M := by
  have a := Nat.mul_le_mul_right N hs.1
  have b := Nat.mul_le_mul_right N hs.2
  rw [mul_assoc,mul_assoc 8001] at a
  rw [mul_assoc,mul_assoc 3000] at b
  have z := Nat.mul_le_mul_left s hn
  have w := Nat.mul_le_mul_left s (show 10000 * (n+1) ≤ 10051*N by omega)
  rw [mul_left_comm,mul_left_comm s 10051,Nat.mul_succ] at w
  omega

theorem signed_window26 (hN : 10000 ≤ N) (hn : N ≤ n)
    (hs : 3683*U ≤ 10000*s ∧ 9999*s ≤ 10000*U)
    (hk : k < s) (hw : 10000*n ≤ 10001*N) (hm : 10004*(U*N) ≤ 10000*M)
    (hm' : 10000*M ≤ 10008*(U*N)) :
    36790*M ≤ 100000*(s*n+k) ∧ s*n+k < M := by
  have a := Nat.mul_le_mul_right N hs.1
  have b := Nat.mul_le_mul_right N hs.2
  rw [mul_assoc,mul_assoc 10000] at a b
  have z := Nat.mul_le_mul_left s hn
  have w := Nat.mul_le_mul_left s (show 10000 * (n+1) ≤ 10002*N by omega)
  rw [mul_left_comm,mul_left_comm s 10002,Nat.mul_succ] at w
  omega

theorem signed11 (_hm : 0 < m) (h : Frequent 3 (elevenSlopes m) elevenSpan) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ M : ℕ in atTop, Pack (11*m) c M := by
  obtain ⟨c,hc,h⟩ := h
  obtain ⟨N₀,hN₀⟩ := eventually_atTop.1 h
  let F := eleven m
  have up := F.scale_pos
  have dp := F.geometry.step_pos
  refine ⟨c / ((↑(2*F.U : ℕ):ℝ)*2^(17*(11*m))),by positivity,?_⟩
  filter_upwards [signed_scale up 10100 (by decide) (by decide)
    (N₀+B (2*F.U)+1)] with M hM
  obtain ⟨N,hn,hN,nm,lo,hi⟩ := hM
  obtain ⟨g,t,gt,v,i,j,Z,sub,size,prime⟩ := hN₀ N (by omega)
  obtain ⟨dv,e⟩ := F.geometry.edge g t gt v i j
  have xy := F.geometry.between g t gt i j
  obtain ⟨k,s,sp,ks,ka,kb,qs⟩ := signed_edge (F.geometry.site_pos g i) xy dv
    (a:=F.slope g i) (b:=F.slope t j) (Nat.mul_div_cancel' (F.site_dvd g i))
    (Nat.mul_div_cancel' (F.site_dvd t j)) (by positivity)
  have hs : 3000*F.U ≤ 8001*s ∧ 2999*s ≤ 3000*F.U := by
    unfold ValidDiff at v
    rw [Nat.dist_eq_sub_of_le gt.le] at v
    have h₀ : 3*(F.Δ:ℝ) ≤ (↑(t.val - g.val : ℕ):ℝ)*F.Δ :=
      by exact_mod_cast Nat.mul_le_mul_right F.Δ v.1
    have h₁ : (↑(t.val - g.val : ℕ):ℝ)*F.Δ ≤ 8*F.Δ :=
      by exact_mod_cast Nat.mul_le_mul_right F.Δ (show t.val-g.val ≤ 8 from v.2)
    obtain ⟨x,y⟩ := abs_lt.mp e
    apply signed_scale11 dp _ _ qs
    · exact_mod_cast (show 2999*(F.Δ:ℝ) ≤ 1000*(↑(F.site t j - F.site g i : ℕ):ℝ)
          by linarith only [x,h₀])
    · exact_mod_cast (show 1000*(↑(F.site t j - F.site g i : ℕ):ℝ) ≤ 8001*F.Δ
          by linarith only [y,h₁])
  refine pack_affine hc (by positivity : 0 < 2*F.U) (by omega) nm
    (by rw [mul_assoc];omega) sp ka kb Z size ?_
  intro n hZ
  have w := sub hZ
  rw [window_eq] at w
  obtain ⟨u,r⟩ := mem_Ioc.mp w
  exact ⟨u.le,(prime n hZ).1,(prime n hZ).2,signed_window11 hN u.le hs ks (by omega) lo hi⟩

theorem signed26 (_hm : 0 < m)
    (h : Frequent 7 (Scheme11TwentySix.slopes m) Scheme13FixedTrials.sample) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ M : ℕ in atTop, Pack (26*m) c M := by
  obtain ⟨c,hc,h⟩ := h
  obtain ⟨N₀,hN₀⟩ := eventually_atTop.1 h
  let F := Scheme11TwentySix.array m
  have up := F.scale_pos
  have dp := F.step_pos
  refine ⟨c / ((↑(2*F.U : ℕ):ℝ)*2^(17*(26*m))),by positivity,?_⟩
  filter_upwards [signed_scale up 10004 (by decide) (by decide)
    (N₀+B (2*F.U)+1)] with M hM
  obtain ⟨N,hn,hN,nm,lo,hi⟩ := hM
  obtain ⟨g,t,gt,v,i,j,Z,sub,size,prime⟩ := hN₀ N (by omega)
  obtain ⟨dv,h₀,h₁⟩ := F.spacing g t gt v i j
  have xy : F.site g i < F.site t j :=
    (Scheme11TwentySix.exists_array m).choose_spec.2.1 g t gt i j
  obtain ⟨k,s,sp,ks,ka,kb,qs⟩ := signed_edge (F.site_bound g i).1 xy dv
    (a:=F.slope g i) (b:=F.slope t j) (Nat.mul_div_cancel' (F.site_dvd g i))
    (Nat.mul_div_cancel' (F.site_dvd t j)) (by positivity)
  have hs : 3683*F.U ≤ 10000*s ∧ 9999*s ≤ 10000*F.U := by
    unfold ValidDiff at v
    rw [Nat.dist_eq_sub_of_le gt.le] at v
    have x := Nat.mul_le_mul_right F.Δ v.1
    have y := Nat.mul_le_mul_right F.Δ (show t.val-g.val ≤ 19 from v.2)
    exact signed_scale26 dp (by omega) (by omega) qs
  refine pack_affine hc (by positivity : 0 < 2*F.U) (by omega) nm
    (by rw [mul_assoc];omega) sp ka kb Z size ?_
  intro n hZ
  obtain ⟨u,r⟩ := mem_Icc.mp (show n ∈ sampleWindow N from sub hZ)
  exact ⟨u,(prime n hZ).1,(prime n hZ).2,signed_window26 hN u hs ks (by omega) lo hi⟩

end
end Erdos287.Scheme14
