import Erdos287.Scheme14Control
import Erdos287.Scheme14RetentionRatio
import Erdos287.Scheme14Retention

namespace Erdos287.Scheme14
open Finset Filter Topology Real Erdos287GapTheory Erdos287GapTheory.AffineSieve
open LocalModel PrimeConditioned Maynard.Cube Transfer Scheme11Grouped Scheme11Box
open Scheme12DoubleBox Scheme13System Scheme13Window Scheme13Limits Scheme13Remainders
open Scheme13Models Scheme13Moments Scheme13Pair Scheme13PairModel Scheme12Transfer
open Scheme11GroupLimits Scheme13TrialAssembly Scheme13ScaledTest Scheme11Applications
open Scheme13Residual Scheme13TrialDiagonal Scheme11MidpointApplication Scheme5 Scheme7
open Scheme12AuxModel (Sites)
open scoped Classical
noncomputable section

variable {G m k W : ℕ} {I J C b δ : ℝ} {A : Fin G × Fin m → ℕ}
  {f : V (k+2) → ℝ} {s : Span}

open Scheme11Product Scheme13ContractedBridge
set_option maxHeartbeats 2200000

theorem frequent_of_upper {d : ℕ} {μ β : ℝ}
    (hp : 0 < d) (hg : 2*d ≤ G) (hmp : 0 < m) (hμ : 0 < μ) (hβ : 0 ≤ β)
    (margin : (d:ℝ)*G+d*β*μ < G*μ)
    (strict : Strict (G*m) b μ β I J C)
    (e : Fin (k+2) ≃ Fin G × Fin m)
    (hpos : ∀ z, 0 < A z) (hinj : Function.Injective A)
    (t : Test f δ) (hd : 0 < δ) (hv : 2*δ < 1/2)
    (hI : mean (squareTest f) = I)
    (hJ : ∀ i, mean (fun x => f x * integrate i f x) = J)
    (hC : mean (paired f) = C)
    (pairBound : ∀ (g : Fin G) {i j : Fin m}, i ≠ j →
      Upper (second s (modulusSeed A) δ (A ∘ e) f (e.symm (g,i)) (e.symm (g,j)))
        (frac s * (2/b*mean (paired f)))) :
    Frequent d A s := by
  have eq : k+2 = G*m := by simpa using Fintype.card_congr e
  have ctl := stable hμ hβ strict
    (setup e hpos hinj t hd hv hI strict.1 hJ hC pairBound)
  obtain ⟨D,hD⟩ := (eventually_curry_iff.mp ctl).exists
  obtain ⟨C₀,hc₀,sq⟩ := Scheme14Retention.ratio (k+2) hd hv
    (fun r => system_comp (system hpos hinj r) e) s t strict.1 D
  obtain ⟨c,hc,p⟩ := Scheme14Retention.popular hp hg hmp hμ margin hc₀
  refine ⟨c,hc,?_⟩
  filter_upwards [hD,sq,eventually_gt_atTop 0] with N hn hsq hn'
  have a := hsq hn.2.2
  rw [show 17*(k+2) = 17*(G*m) by rw [eq]] at a
  exact p (Nat.cast_pos.mpr hn') (loss_pos N) hn.1 hn.2.1 a

end
end Erdos287.Scheme14
