import Erdos287.Scheme16GreedyFinish

namespace Erdos287.Scheme16Greedy
open Filter Real Finset Scheme14 Scheme14Digit Scheme15Completion
open scoped Classical
noncomputable section
set_option maxHeartbeats 1300000

variable {M N d : ℕ} {A P R D : Finset ℕ} {c : ℝ}

variable {Q : Finset ℕ}

theorem assemble (v : Economy M d N R c)
    (ps : ∀ n∈P, Safe M A n ∧ n∉R ∧ n ∣ Nat.lcmUpto (Nat.sqrt M))
    (qs : ∀ n∈Q, Safe M A n ∧ n∉R ∧ n∉P ∧ n ∣ Nat.lcmUpto (cut N))
    (enough : 103/1000 ≤ (mass P:ℝ)) (qsize : c ≤ (mass Q:ℝ))
    (rs : ∀ z ∈ R, Safe M A z ∧ z ∣ Nat.lcmUpto (Nat.sqrt M))
    (run : ∀ X : Finset ℕ, (∀ z ∈ R, Safe M X z) →
      (mass X).den ∣ Nat.lcmUpto (Nat.sqrt M) →
      ∃ D ⊆ R, (mass (X \ D)).den ∣ Nat.lcmUpto (cut N) ∧
        ∀ q : ℚ, q.den ∣ Nat.lcmUpto (cut N) → κ N ≤ (d:ℝ)*q → (d:ℝ)*q ≤ 8*κ N →
          ∃ S ⊆ R \ D, mass S = q)
    (g : (mass A).den ∣ Nat.lcmUpto (Nat.sqrt M))
    (lo : 1+2/log M ≤ (mass A:ℝ)) (hi : (mass A:ℝ) ≤ 1+103/1000) : Completed M A := by
  have xp := Nat.cast_pos (α:=ℝ) |>.mpr v.mp
  have u : 2/(M:ℝ) ≤ 1/2/log M := v.unit.trans v.step
  have pos : 0≤1/log M := one_div_nonneg.mpr (log_nonneg (by exact_mod_cast v.mp))
  have w : 2/log M = 2*(1/log M) := by ring
  have r : 1/2/log M = (1/log M)/2 := by ring
  have pa : P ⊆ A := fun n hn => (ps n hn).1.1
  obtain ⟨T,t,l,h⟩ := reduce v.mp (fun n hn => (ps n hn).1.2.2.2.2.1) pa
    (show 1+1/log M ≤ (mass A:ℝ) by linarith only [lo,pos,w])
    (by linarith only [hi,enough,pos])
  have rT : ∀ z ∈ R, Safe M (A \ T) z :=
    keep_safe (fun z hz => (rs z hz).1) (fun z hz => (ps _ (t hz)).1.2.2.2.1)
      (disjoint_left.mpr (fun z hr ht => (ps z (t ht)).2.1 hr))
  obtain ⟨D,dr,den,final_step⟩ := run _ rT
    (keep_den (t.trans pa) (fun z hz => (ps z (t hz)).2.2) g)
  have dx : D ⊆ A \ T := fun z hz => (rT _ (dr hz)).1
  refine finish v (X:=(A \ T) \ D) (sdiff_subset.trans sdiff_subset) ?_ ?_
    (fun z hz => ⟨(qs z hz).1,(qs z hz).2.1,(qs z hz).2.2.2⟩) qsize ?_
    rs den final_step ?_ ?_
  · intro z hz
    obtain ⟨i,bad⟩ := mem_sdiff.mp hz
    by_cases inT : z ∈ T
    · exact ⟨(ps z (t inT)).1,(ps z (t inT)).2.2⟩
    have inD : z ∈ D :=
      of_not_not (fun hD => bad (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨i,inT⟩,hD⟩))
    exact rs z (dr inD)
  · intro z hz
    obtain ⟨sa,r,avoid,_⟩ := qs z hz
    exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨sa.1,fun h => avoid (t h)⟩,fun h => r (dr h)⟩
  · intro z hz
    obtain ⟨r,nd⟩ := mem_sdiff.mp hz
    exact mem_sdiff.mpr ⟨(rT _ r).1,nd⟩
  · have bound : (mass D:ℝ) ≤ 1/2/log M := by
      refine (mass_upper v.mp (fun z hz => (rs _ (dr hz)).1.2.2.2.2.1)).trans
        (le_trans ?_ v.loss)
      gcongr
    rw [sub_mass dx]
    linarith only [bound,l,r]
  · have nn : 0 ≤ (mass D:ℝ) := by rw [cast_mass];exact sum_nonneg (fun _ _ => by positivity)
    rw [sub_mass dx]
    linarith only [h,nn,u,pos,w,r]

end
end Erdos287.Scheme16Greedy
