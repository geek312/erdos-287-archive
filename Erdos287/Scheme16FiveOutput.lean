import Erdos287.Scheme16FiveGrid
import Erdos287.Scheme15Consecutive
import Erdos287.Scheme15GridOutput

/-! Simultaneous disjoint pair counts at the compressed thresholds. -/
namespace Erdos287.Scheme16Tuned
open Scheme15 Scheme5
open Scheme12ExplicitFar (tower)
noncomputable section
set_option maxHeartbeats 1400000

open Scheme12ExplicitFar Scheme13SparseLayouts Scheme12FarAssembly in
theorem five {M : ℕ}
    (s : ∀ F : Layout 1 (2^525), Good F → ∀ N ≥ tower 240000, Scheme15Trial.Good 1 (slopes F) N)
    (big : 2^tower 2128 ≤ M) : Many (5*2^525) (2499/10000) M := by
  obtain ⟨F,gf,lim,sb⟩ := Scheme16FiveGrid.consecutive
  have sm := lim.trans (Scheme14NineGrid.tower_mono (by decide : 2656 ≤ 240000))
  refine consecutive (h:=2128) (t:=240000) (d:=1) F.site gf.lower F.step_pos sm (by decide)
    (by decide) (by decide) sb big ?_ ?_ (s F gf)
  · intro g i
    exact ⟨(F.site_bound g i).1,(F.site_bound g i).2,
      (F.site_bound g i).2.trans gf.small,F.site_dvd g i⟩
  intro g h gh _ i j
  let a := pos 1 h-pos 1 g
  have l : 2 ≤ a := by unfold a pos; split_ifs <;> omega
  have u : a ≤ 8 := by unfold a pos; split_ifs <;> omega
  refine ⟨a,l,u,?_,F.spacing g h gh i j⟩
  have : (a:ℝ) ≤ 8 := by exact_mod_cast u
  linarith only [this]

open Finset Real Scheme5 Scheme9Isolation Scheme12ExplicitFar Scheme12FarAssembly
open Scheme13ClosedGRHFar Scheme13FarWindow Scheme14 Scheme15
open Scheme15Far (sample_comparison image onset selection)
set_option maxHeartbeats 1400000

variable {X Y : ℕ}

theorem profile (hX : 2^tower 2131 ≤ X) (lo : 2*X ≤ Y) (hi : Y ≤ 104*X) :
    ∃ d, 2 ≤ d ∧ 369*((d+3)*X) ≤ 1000*Y ∧ 74*Y ≤ 100*(d*X) ∧
      ∃ F : Layout d (2^525), Scheme13SparseLayouts.Good F ∧
      onset F (tower 240000) ≤ X := by
  obtain ⟨d,h,hd,l,u⟩ := selection lo hi
  obtain ⟨F,hF,hu,hb⟩ := Scheme16FiveGrid.layouts (Or.inr h)
  have hp : 0 < F.D := (F.site_bound 0 ⟨0,pow_pos (by decide : (0:ℕ)<2) _⟩).1.trans_le
    (F.site_bound 0 ⟨0,pow_pos (by decide : (0:ℕ)<2) _⟩).2
  exact ⟨d,hd,l,u,F,hF,stage_onset hp hb (hu.trans (tower_mono (by decide)))
    (by decide) (by decide) hX⟩

theorem far_count_of_trial
    (input : ∀ {d : ℕ} {F : Layout d (2^525)}, Scheme13SparseLayouts.Good F →
      ∀ {N : ℕ}, tower 240000 ≤ N → Scheme15Trial.Good 1 (slopes F) N)
    (hX : 2^tower 2131 ≤ X) (lo : 2*X ≤ Y) (hi : Y ≤ 104*X) :
    Scheme14.Either (5*(2^525)) (factor (5*(2^525))) X Y := by
  obtain ⟨d,hd,l,u,F,hF,big⟩ := profile hX lo hi
  let N := sample F (min Y (d*X)) 2
  obtain ⟨hn,yn,nx⟩ := sample_comparison F big lo hi hd u
  obtain ⟨g,h,gh,_,i,j,T,sub,sz,hits⟩ := input hF hn
  obtain ⟨M,choice,k,kp,Z,card,good⟩ := Scheme15Far.image F big lo hd l u gh i j T sub hits
  have le : X ≤ Y := Nat.le_trans (Nat.le_mul_of_pos_left X (by decide : (0:ℕ)<2)) lo
  have xm : X ≤ M := choice.elim (fun e => e.ge) (fun e => le.trans_eq e.symm)
  have my : M ≤ Y := choice.elim (fun e => e.le.trans le) (fun e => e.le)
  have npos : 0 < N := (tower_pos 240000).trans_le hn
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

end
end Erdos287.Scheme16Tuned
