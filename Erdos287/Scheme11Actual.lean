import Erdos287.Scheme11ElevenCollapse
import Erdos287.Scheme11ElevenData

/-! A family of actual eleven-group transforms, including every test function. -/
namespace Erdos287.Scheme11Actual
open Finset Filter Erdos287GapTheory.AffineSieve LocalModel
open Scheme7 Scheme10Sieve Scheme11Grouped Scheme11Rows Scheme11Eleven Scheme11ElevenData
open Scheme10Far (Expansion RosserCut)
open scoped Classical
noncomputable section

def pick (red : Bool) (B : ℕ) (f : (ℕ → ℝ) → ℝ) : Expansion :=
  if h : ∃ E, Fits red B f E then h.choose else ⟨∅,0,0,0,0⟩

private theorem picked {red : Bool} {B : ℕ} {f : (ℕ → ℝ) → ℝ}
    (h : ∃ E, Fits red B f E) : Fits red B f (pick red B f) := by
  rw [pick,dif_pos h]
  exact h.choose_spec

variable {m : ℕ} (F : ElevenArray m) (P T : ℕ → ℕ) (l : ℕ → (Site m → ℕ) → ℝ)
  (cut : ℕ → RosserCut)

def expansions : Rows m where
  mass N := pick false (P N*T N^2) fun f => ∑ n ∈ Icc (N+1) (201*N/200),
    presieve (P N) n * weight (slope F) (support (T N) (P N)) (l N) n * f n
  first g i N := pick true (slope F (g,i)*(P N*T N^2)) fun f =>
    ∑ n ∈ Icc (N+1) (201*N/200), presieve (P N) n *
      weight (slope F) (marked (T N) (P N) (g,i) (g,i)) (l N) n * f (line F (g,i) n)
  pair g i j N := pick true (slope F (g,i)*(P N*(T N^2*⌊(cut N).D⌋₊))) fun f =>
    ∑ n ∈ Icc (N+1) (201*N/200), presieve (P N) n *
      weight (slope F) (marked (T N) (P N) (g,i) (g,j)) (l N) n *
      (cut N).sift (line F (g,j) n) * f (line F (g,i) n)
  cut _ _ _ := cut

private theorem window (N : ℕ) : elevenWindow N = Icc (N+1) (201*N/200) := by
  ext; simp [elevenWindow]

theorem actual_transforms (s : ∀ N, System (slope F) (P N)) (ht : ∀ N, T N ≤ N)
    (hp : ∀ᶠ N in atTop, 0 < T N) (hc : ∀ᶠ N in atTop, (cut N).D ≤ N) :
    Transforms F (fun N => data (P N) (T N) (l N) (s N).pos (ht N))
      (expansions F P T l cut) := by
  constructor
  · filter_upwards [hp,eventually_ge_atTop 200] with N t n
    have h := picked (mass_rows (s N) (l N) t (Nat.succ_pos N) (U:=201*N/200) (by omega))
    refine ⟨fun u hu => ⟨Nat.succ_le_of_lt (Nat.zero_le _ |>.trans_lt (h.1 u hu).1),
      (h.1 u hu).1⟩,fun f => ?_⟩
    simp_rw [window,sq_zero]
    exact h.2.2 f
  · intro g i
    filter_upwards [hp,eventually_ge_atTop 200] with N t n
    have h := picked (one_rows (s N) (l N) t (L:=N+1) (U:=201*N/200) (by omega) (g,i))
    refine ⟨valid h.1,fun f => ?_⟩
    simp_rw [window,sq_one]
    exact h.2.2 f
  · intro g i j ne
    filter_upwards [hp,hc,eventually_ge_atTop 200] with N t c n
    have neq : ((g,i) : Site m) ≠ (g,j) := fun e => ne (congrArg Prod.snd e)
    have h := picked (pair_rows (s N) (l N) t (L:=N+1) (U:=201*N/200) (by omega) neq (cut N))
    refine ⟨valid h.1,c,fun f => ?_⟩
    simp_rw [window,sq_two]
    exact h.2.2 f

end
end Erdos287.Scheme11Actual
