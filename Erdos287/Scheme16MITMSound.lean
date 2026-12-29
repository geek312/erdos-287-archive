import Erdos287.Scheme16MITMSums
namespace Erdos287.Scheme16MITM
open Finset Scheme4 Scheme15A3
set_option maxHeartbeats 400000
set_option maxRecDepth 48000

variable {p i j l b : ℕ}

theorem mitm_sound (hp : 0<p) (ij : i ≠ j) (test : mitm p i j l b = true)
    (S : Finset ℕ) (a : i ∈ S) (c : j ∈ S) (sub : S ⊆ Icc l b) :
    ¬ p ∣ cofactorNumerator b S := by
  intro h
  let D := lcmUpTo b
  let ks := free l b i j
  let xs := ks.take (ks.length/2)
  let ys := ks.drop (ks.length/2)
  let F := (S.erase i).erase j
  have avail (k : ℕ) (hk : k ∈ F) : k ∈ xs ∨ k ∈ ys := by
    obtain ⟨nj,t⟩ := mem_erase.mp hk
    obtain ⟨ni,e⟩ := mem_erase.mp t
    obtain ⟨low,high⟩ := mem_Icc.mp (sub e)
    apply List.mem_append.mp
    rw [show xs++ys=ks from List.take_append_drop ..]
    exact List.mem_filter.mpr ⟨List.mem_range'.mpr ⟨k-l,by omega,by omega⟩,by simp [ni,nj]⟩
  let T := F.filter fun k => k ∈ xs
  let U := F \ T
  have inc : T ⊆ F := filter_subset _ _
  have lt (k : ℕ) (hk : k ∈ T) : k ∈ xs := (mem_filter.mp hk).2
  have rt (k : ℕ) (hk : k ∈ U) : k ∈ ys := by
    obtain ⟨f,e⟩ := mem_sdiff.mp hk
    exact (avail k f).resolve_left (fun v => e (mem_filter.mpr ⟨f,v⟩))
  have norm : cofactorNumerator b S = D/i + D/j + total D T + total D U := by
    change (∑ k ∈ S,D/k) = _
    have jj : j ∈ S.erase i := mem_erase.mpr ⟨ij.symm,c⟩
    have eq : total D U + total D T = total D F := sum_sdiff inc
    have l₁ : total D (S.erase i)+D/i = total D S := sum_erase_add _ _ a
    have l₂ : total D F+D/j = total D (S.erase i) := sum_erase_add _ _ jj
    change total D S = _
    omega
  rw [norm] at h
  exact collision hp lt rt h test

end Erdos287.Scheme16MITM
