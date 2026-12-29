import Erdos287.PowerRange
import Erdos287.Scheme9Integration
import Erdos287.Scheme9RHMesh
import Erdos287.PowerRows.R0000
import Erdos287.PowerRows.R0048
import Erdos287.PowerRows.R0096
import Erdos287.PowerRows.R0144
import Erdos287.PowerRows.R0192
import Erdos287.PowerRows.R0240
import Erdos287.PowerRows.R0288
import Erdos287.PowerRows.R0336
import Erdos287.PowerRows.R0384
import Erdos287.PowerRows.R0432
import Erdos287.PowerRows.R0480
import Erdos287.PowerRows.R0528
import Erdos287.PowerRows.R0576
import Erdos287.PowerRows.R0624
import Erdos287.PowerRows.R0672
import Erdos287.PowerRows.R0720
import Erdos287.PowerRows.R0768
import Erdos287.PowerRows.R0816
import Erdos287.PowerRows.R0864
import Erdos287.PowerRows.R0912
import Erdos287.PowerRows.R0960
import Erdos287.PowerRows.R1008
import Erdos287.PowerRows.R1056
import Erdos287.PowerRows.R1104
import Erdos287.PowerRows.R1152
import Erdos287.PowerRows.R1200
import Erdos287.PowerRows.R1248
import Erdos287.PowerRows.R1296
import Erdos287.PowerRows.R1344
import Erdos287.PowerRows.R1392
import Erdos287.PowerRows.R1440
import Erdos287.PowerRows.R1488
import Erdos287.PowerRows.R1536
import Erdos287.PowerRows.R1584
import Erdos287.PowerRows.R1632
import Erdos287.PowerRows.R1680
import Erdos287.PowerRows.R1728
import Erdos287.PowerRows.R1776
import Erdos287.PowerRows.R1824
import Erdos287.PowerRows.R1872
import Erdos287.PowerRows.R1920
import Erdos287.PowerRows.R1968
import Erdos287.PowerRows.R2016
import Erdos287.PowerRows.R2064
import Erdos287.PowerRows.R2112
import Erdos287.PowerRows.R2160
import Erdos287.PowerRows.R2208
import Erdos287.PowerRows.R2256
import Erdos287.PowerRows.R2304
import Erdos287.PowerRows.R2352
import Erdos287.PowerRows.R2400
import Erdos287.PowerRows.R2448
import Erdos287.PowerRows.R2496
import Erdos287.PowerRows.R2544
import Erdos287.PowerRows.R2592
import Erdos287.PowerRows.R2640
import Erdos287.PowerRows.R2688
import Erdos287.PowerRows.R2736
import Erdos287.PowerRows.R2784
import Erdos287.PowerRows.R2832
import Erdos287.PowerRows.R2880
import Erdos287.PowerRows.R2928
import Erdos287.PowerRows.R2976
import Erdos287.PowerRows.R3024
import Erdos287.PowerRows.R3072
import Erdos287.PowerRows.R3120
import Erdos287.PowerRows.R3168
import Erdos287.PowerRows.R3216
import Erdos287.PowerRows.R3264
import Erdos287.PowerRows.R3312
import Erdos287.PowerRows.R3360
import Erdos287.PowerRows.R3408
import Erdos287.PowerRows.R3456
import Erdos287.PowerRows.R3504
import Erdos287.PowerRows.R3552
import Erdos287.PowerRows.R3600
import Erdos287.PowerRows.R3648
import Erdos287.PowerRows.R3696
import Erdos287.PowerRows.R3744
import Erdos287.PowerRows.R3792
import Erdos287.PowerRows.R3840
import Erdos287.PowerRows.R3888
import Erdos287.PowerRows.R3936
import Erdos287.PowerRows.R3984
import Erdos287.PowerRows.R4032
import Erdos287.PowerRows.R4080
import Erdos287.PowerRows.R4128

/-! Reassemble the complete ladder, using the former maximum cutoff only
to cover the initial segment. The rational cover uses 2.71 < exp 1. -/
namespace Erdos287.Power
open Erdos287GapTheory

theorem chain : Span (493 * 10^200) (224 * 10^1998) :=
  (bridge (bridge (bridge (bridge (bridge (bridge (test_sound checkR0000)
  (test_sound checkR0048))
  (bridge (test_sound checkR0096)
  (bridge (test_sound checkR0144)
  (test_sound checkR0192))))
  (bridge (bridge (test_sound checkR0240)
  (test_sound checkR0288))
  (bridge (test_sound checkR0336)
  (bridge (test_sound checkR0384)
  (test_sound checkR0432)))))
  (bridge (bridge (bridge (test_sound checkR0480)
  (test_sound checkR0528))
  (bridge (test_sound checkR0576)
  (bridge (test_sound checkR0624)
  (test_sound checkR0672))))
  (bridge (bridge (test_sound checkR0720)
  (bridge (test_sound checkR0768)
  (test_sound checkR0816)))
  (bridge (test_sound checkR0864)
  (bridge (test_sound checkR0912)
  (test_sound checkR0960))))))
  (bridge (bridge (bridge (bridge (test_sound checkR1008)
  (test_sound checkR1056))
  (bridge (test_sound checkR1104)
  (bridge (test_sound checkR1152)
  (test_sound checkR1200))))
  (bridge (bridge (test_sound checkR1248)
  (bridge (test_sound checkR1296)
  (test_sound checkR1344)))
  (bridge (test_sound checkR1392)
  (bridge (test_sound checkR1440)
  (test_sound checkR1488)))))
  (bridge (bridge (bridge (test_sound checkR1536)
  (test_sound checkR1584))
  (bridge (test_sound checkR1632)
  (bridge (test_sound checkR1680)
  (test_sound checkR1728))))
  (bridge (bridge (test_sound checkR1776)
  (bridge (test_sound checkR1824)
  (test_sound checkR1872)))
  (bridge (test_sound checkR1920)
  (bridge (test_sound checkR1968)
  (test_sound checkR2016)))))))
  (bridge (bridge (bridge (bridge (bridge (test_sound checkR2064)
  (test_sound checkR2112))
  (bridge (test_sound checkR2160)
  (bridge (test_sound checkR2208)
  (test_sound checkR2256))))
  (bridge (bridge (test_sound checkR2304)
  (bridge (test_sound checkR2352)
  (test_sound checkR2400)))
  (bridge (test_sound checkR2448)
  (bridge (test_sound checkR2496)
  (test_sound checkR2544)))))
  (bridge (bridge (bridge (test_sound checkR2592)
  (test_sound checkR2640))
  (bridge (test_sound checkR2688)
  (bridge (test_sound checkR2736)
  (test_sound checkR2784))))
  (bridge (bridge (test_sound checkR2832)
  (bridge (test_sound checkR2880)
  (test_sound checkR2928)))
  (bridge (test_sound checkR2976)
  (bridge (test_sound checkR3024)
  (test_sound checkR3072))))))
  (bridge (bridge (bridge (bridge (test_sound checkR3120)
  (test_sound checkR3168))
  (bridge (test_sound checkR3216)
  (bridge (test_sound checkR3264)
  (test_sound checkR3312))))
  (bridge (bridge (test_sound checkR3360)
  (bridge (test_sound checkR3408)
  (test_sound checkR3456)))
  (bridge (test_sound checkR3504)
  (bridge (test_sound checkR3552)
  (test_sound checkR3600)))))
  (bridge (bridge (bridge (test_sound checkR3648)
  (test_sound checkR3696))
  (bridge (test_sound checkR3744)
  (bridge (test_sound checkR3792)
  (test_sound checkR3840))))
  (bridge (bridge checkR3888
  (bridge (test_sound checkR3936)
  (test_sound checkR3984)))
  (bridge (test_sound checkR4032)
  (bridge (test_sound checkR4080)
  (test_sound checkR4128))))))))

theorem ordered_max {k M : ℕ} (h : Exceptional k M) (hM : ExceptionalMax M) :
    224 * 10^1998 < M := by
  by_contra! hi
  obtain ⟨A,hA,rfl⟩ := hM
  have old := (Erdos287PrimeTheory.exceptional_arity_cutoffs h).2
  have low := Scheme9.max_cutoff hA (by omega)
  exact chain _ low hi ⟨A,hA,rfl⟩

theorem arity_of_max {k M : ℕ} (h : Exceptional k M) (cut : 224 * 10^1998 < M) :
    96 * 10^1998 < k := by
  have span : 25 * M < 58 * k := by
    have hr : 25*(M:ℝ) < 58*(k:ℝ) := by
      linarith only [(Erdos287PrimeTheory.exceptional_arity_envelope h).2]
    exact_mod_cast hr
  omega

end Erdos287.Power
