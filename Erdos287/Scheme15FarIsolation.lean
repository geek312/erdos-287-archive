import Erdos287.Scheme15FarImage
import Erdos287.Scheme15Consecutive
import Erdos287.Scheme14EntropyCutoff

/-! A common pair of sites determines a common choice of scale. The
threshold for both starts is computed with the single-site bound. -/
namespace Erdos287.Scheme15Far
open Finset Real Scheme5 Scheme9Isolation Scheme12ExplicitFar Scheme12FarAssembly
open Scheme13ClosedGRHFar Scheme13FarWindow Scheme14 Scheme15
noncomputable section
set_option maxHeartbeats 1400000

variable {X Y : ℕ}

theorem profile (hX : 2^tower 4389 ≤ X) (lo : 2*X ≤ Y) (hi : Y ≤ 104*X) :
    ∃ d, 2 ≤ d ∧ 369*((d+3)*X) ≤ 1000*Y ∧ 74*Y ≤ 100*(d*X) ∧
      ∃ F : Layout d Scheme12SparseGrid.m, Scheme13SparseLayouts.Good F ∧
      onset F (tower 40000) ≤ X := by
  obtain ⟨d,h,hd,l,u⟩ := selection lo hi
  obtain ⟨F,hF,hp,hb⟩ := layout_for h
  exact ⟨d,hd,l,u,F,hF,stage_onset hp hb (hF.limit.trans (tower_mono (by decide)))
    (by decide) (by decide) hX⟩

theorem far_count_of_trial
    (input : ∀ {d : ℕ} {F : Layout d Scheme12SparseGrid.m}, Scheme13SparseLayouts.Good F →
      ∀ {N : ℕ}, tower 40000 ≤ N → Scheme15Trial.Good 1 (slopes F) N)
    (hX : 2^tower 4389 ≤ X) (lo : 2*X ≤ Y) (hi : Y ≤ 104*X) :
    Scheme14.Either (5*Scheme12SparseGrid.m) (factor (5*Scheme12SparseGrid.m)) X Y := by
  obtain ⟨d,hd,l,u,F,hF,big⟩ := profile hX lo hi
  let N := sample F (min Y (d*X)) 2
  obtain ⟨hn,yn,nx⟩ := sample_comparison F big lo hi hd u
  obtain ⟨g,h,gh,_,i,j,T,sub,sz,hits⟩ := input hF hn
  obtain ⟨M,choice,k,kp,Z,card,good⟩ := image F big lo hd l u gh i j T sub hits
  have le : X ≤ Y := Nat.le_trans (Nat.le_mul_of_pos_left X (by decide : (0:ℕ)<2)) lo
  have xm : X ≤ M := choice.elim (fun e => e.ge) (fun e => le.trans_eq e.symm)
  have my : M ≤ Y := choice.elim (fun e => e.le.trans le) (fun e => e.le)
  have npos : 0 < N := (tower_pos 40000).trans_le hn
  have mx : 0 < M := (pow_pos (by decide : 0 < (2:ℕ)) _).trans_le (hX.trans xm)
  have mu : M ≤ tower 240000 * N :=
    (my.trans yn).trans (Nat.mul_le_mul_right N (hF.limit.trans (tower_mono (by decide))))
  have r := sz.move Scheme15Trial.c_pos npos mx (tower_pos 240000) mu
    (nx.trans (Nat.pow_le_pow_left xm 2))
  rw [← card] at r
  have hit := sub_pack kp r my good
  rcases choice with rfl | rfl
  · exact Or.inl hit
  · exact Or.inr hit

theorem far_isolation_Z4389 (grh : GRHPrimeDiscrepancyBound 1 (10^10))
    {X Y : ℕ} (hX : 2^tower 4389 ≤ X) (hlo : 2*X ≤ Y) (hhi : Y ≤ 104*X) :
    ¬ (ExceptionalMax X ∧ ExceptionalMax Y) := by
  rintro ⟨ex,ey⟩
  obtain ⟨d,hd,l,u,F,hF,big⟩ := profile hX hlo hhi
  obtain ⟨hn,_,_⟩ := sample_comparison F big hlo hhi hd u
  have box := window grh (allowance le_rfl constant_one hn) (onset_ten.trans hn)
    hF rfl (Scheme12FarCDF.log_onset hn)
  obtain ⟨w,hw,hc⟩ := window_moments F box
  have test := moment_surplus_of_controlled (d:=1) (by decide) (by norm_num) (by norm_num) hc
  obtain ⟨n,mem,i,k,ik,_,hp,hq⟩ := pair_of_moment_surplus (by decide) (by decide) hw test
  obtain ⟨a,ha⟩ := card_pos.mp hp
  obtain ⟨b,hb⟩ := card_pos.mp hq
  obtain ⟨M,choice,z,_,Z,card,good⟩ := image F big hlo hd l u ik a b {n}
    (singleton_subset_iff.mpr mem) (by
      intro t ht
      rw [mem_singleton.mp ht]
      exact ⟨(mem_filter.mp ha).2,(mem_filter.mp hb).2⟩)
  have xp : ExceptionalMax M := choice.elim (fun e => e.symm ▸ ex) (fun e => e.symm ▸ ey)
  have le : X ≤ Y := Nat.le_trans (Nat.le_mul_of_pos_left X (by decide : (0:ℕ)<2)) hlo
  have my : M ≤ Y := choice.elim (fun e => e.le.trans le) (fun e => e.le)
  obtain ⟨start,hstart⟩ := card_pos.mp (show 0 < Z.card by rw [card,card_singleton];decide)
  obtain ⟨low,high,pair⟩ := good start hstart
  obtain ⟨A,hA,rfl⟩ := xp
  have absent := pair.avoid my (S:=A)
    (fun a ha => ⟨lt_of_lt_of_le (by decide : 0 < 2) (hA.two_le a ha), A.le_max' a ha⟩)
    (by simpa [mass,one_div] using hA.sum_inv_eq_one)
  have lt : (A.min' hA.nonempty:ℝ) < (start:ℝ)+1 := by
    linarith only [Scheme13Near.harmonic_upper hA, low]
  have idx : A.min' hA.nonempty < start+1 := by exact_mod_cast lt
  exact (hA.gap_le_two start (Nat.le_of_lt_succ idx) high).elim absent.1 absent.2

theorem far_isolation (grh : GRHPrimeDiscrepancyBound 1 (10^10))
    {X Y : ℕ} (hX : 2^tower 4390 ≤ X) (hlo : 2*X ≤ Y) (hhi : Y ≤ 104*X) :
    ¬ (ExceptionalMax X ∧ ExceptionalMax Y) :=
  far_isolation_Z4389 grh ((raise_two (tower_mono (by decide : 4389 ≤ 4390))).trans hX) hlo hhi

end
end Erdos287.Scheme15Far
