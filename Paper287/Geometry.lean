import Paper287.Chains
import Mathlib.Algebra.Ring.Parity

/-!
# Compatibility of the deletion families

The right endpoints of runs of D are mutually nonadjacent. We protect A
and the closed neighbourhood of the even sites V before choosing the two
disjoint families of odd sites J and R.
-/

namespace Paper287.Geometry
open Finset

def forbidden (L M : ℕ) (D A V : Finset ℕ) : Finset ℕ :=
  (Ioo (L + 1) M).filter fun n =>
    n ∈ D ∧ n + 1 ∉ D ∧ n ∉ A ∧ n ∉ V ∧ n + 1 ∉ V ∧ n - 1 ∉ V

def Safe (L M : ℕ) (B V : Finset ℕ) (n : ℕ) : Prop :=
  n ∈ Ioo (L + 1) M ∧ Odd n ∧ n ∉ B ∧ n + 1 ∉ B ∧ n - 1 ∉ B ∧
    n + 1 ∉ V ∧ n - 1 ∉ V

theorem positions {L M : ℕ} {D A V J R : Finset ℕ}
    (hv : ∀ n ∈ V, n ∈ Ioo (L + 1) M ∧ Even n)
    (hs : ∀ n ∈ J ∪ R, Safe L M (forbidden L M D A V) V n)
    (hd : Disjoint J R) :
    let B := forbidden L M D A V
    B ∪ (J ∪ V) ∪ R ∈ Chains.deletions (Ioo (L + 1) M) ∧
      Disjoint (J ∪ V) B ∧ Disjoint (B ∪ (J ∪ V)) R := by
  intro B
  have f (n : ℕ) (hn : n ∈ B) :
      n ∈ Ioo (L + 1) M ∧ n ∈ D ∧ n + 1 ∉ D ∧ n ∉ A ∧
        n ∉ V ∧ n + 1 ∉ V ∧ n - 1 ∉ V := mem_filter.mp hn
  have s : ∀ n ∈ J ∪ R, Safe L M B V n := hs
  have classify : ∀ n ∈ B ∪ (J ∪ V) ∪ R, n ∈ B ∨ n ∈ V ∨ n ∈ J ∪ R := by
    simp only [mem_union]
    tauto
  refine ⟨Chains.mem_deletions.mpr ⟨?_, ?_⟩, disjoint_left.mpr ?_, disjoint_left.mpr ?_⟩
  · intro n hn
    rcases classify n hn with hb | he | ho
    · exact (f n hb).1
    · exact (hv n he).1
    · exact (s n ho).1
  · intro n hn hn'
    rcases classify n hn with hb | he | ho
    · obtain ⟨_, _, hD, _, _, hV, _⟩ := f n hb
      rcases classify _ hn' with hb' | he' | ho'
      · exact hD (f _ hb').2.1
      · exact hV he'
      · exact (s _ ho').2.2.2.2.1 (by simpa using hb)
    · rcases classify _ hn' with hb' | he' | ho'
      · exact (f _ hb').2.2.2.2.2.2 (by simpa using he)
      · obtain ⟨a, ha⟩ := (hv n he).2
        obtain ⟨b, hb⟩ := (hv _ he').2
        omega
      · exact (s _ ho').2.2.2.2.2.2 (by simpa using he)
    · obtain ⟨_, ⟨a, ha⟩, _, hB, _, hV, _⟩ := s n ho
      rcases classify _ hn' with hb' | he' | ho'
      · exact hB hb'
      · exact hV he'
      · obtain ⟨b, hb⟩ := (s _ ho').2.1
        omega
  · intro n hn hb
    rcases mem_union.mp hn with hj | he
    · exact (s n (mem_union_left R hj)).2.2.1 hb
    · exact (f n hb).2.2.2.2.1 he
  · intro n hn hr
    obtain ⟨_, ⟨a, ha⟩, hB, _⟩ := s n (mem_union_right J hr)
    rcases mem_union.mp hn with hb | h
    · exact hB hb
    rcases mem_union.mp h with hj | he
    · exact disjoint_left.mp hd hj hr
    · obtain ⟨b, hb⟩ := (hv n he).2
      omega

end Paper287.Geometry
