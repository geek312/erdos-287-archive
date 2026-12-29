import verification.weighted.Scheme13FreeDimension
import verification.Scheme13DimensionBand

/-! The same dimension intervals hold after optimizing over unequal row
sizes, arbitrary positive row weights and signed site scores. -/
namespace Erdos287.Scheme13OptimalRows
open Real Finset Scheme13FreeDimension Scheme13RowGram Scheme13GroupGram
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 5000
variable {K : ℕ} {θ D : ℝ}

theorem include_uniform (h : Scheme13DimensionFloor.Required K θ D) : Weighted K θ D := by
  obtain ⟨G,d,m,z,x,b,δ,f,hk,_,hd,cap,hδ,hb,ht,hD,hf,v,hi,p⟩ := h
  refine ⟨G,m,fun g i => z (g,i),fun _ _ => 1,x,fun _ => 1,d,b,δ,f,hk,
    (fun _ _ _ _ e => z.injective e),by positivity,fun _ => one_pos,?_,
    hδ,hb,ht,hD,hf,v,hi,?_⟩
  · intro S a
    have c := cap S (fun j jh k kh l => a j jh k kh ⟨l.1.le,l.2.le⟩)
    simpa using c
  · have eq : (∑ g, price δ f (fun i => z (g,i)) (fun _ => 1) b / (1:ℝ)) =
        hits δ f + 2/b*off δ f z := by
      simp only [price,div_one,sum_add_distrib,← mul_sum]
      rw [total_eq z]
      simp only [squares,one_pow,single,one_mul,off]
    rw [eq,← total_eq z]
    exact p

theorem pos (h : Weighted K θ D) : 0 < K := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,hk,_⟩ := h
  omega

theorem lower26 (h : Weighted K (27/50) 3200) : 2^11329915 < K :=
  Scheme13DimensionBand.bits (pos h) (minimum26 h) (by norm_num)

theorem lower145 (h : Weighted K (673/1250) 1000000) : 2^64595412104 < K :=
  Scheme13DimensionBand.bits (pos h) (minimum145 h) (by norm_num)

theorem minimize {t : ℕ} (h : Weighted t θ D) :
    ∃ K, IsLeast {u : ℕ | Weighted u θ D} K ∧ K ≤ t := by
  have ex : ∃ u, Weighted u θ D := ⟨t,h⟩
  exact ⟨Nat.find ex,⟨Nat.find_spec ex,fun _ hu => Nat.find_min' ex hu⟩,Nat.find_min' ex h⟩

theorem band26 : ∃ K, IsLeast {u : ℕ | Weighted u (27/50) 3200} K ∧
    2^11329915 < K ∧ K ≤ 26*2^11343100 := by
  obtain ⟨K,h,u⟩ := minimize (include_uniform Scheme13DimensionBand.top26.1)
  exact ⟨K,h,lower26 h.1,u⟩

theorem band145 : ∃ K, IsLeast {u : ℕ | Weighted u (673/1250) 1000000} K ∧
    2^64595412104 < K ∧ K ≤ 145*2^64595665000 := by
  obtain ⟨K,h,u⟩ := minimize (include_uniform Scheme13DimensionBand.top145.1)
  exact ⟨K,h,lower145 h.1,u⟩

end
end Erdos287.Scheme13OptimalRows
