import FengWangKac.BoltzmannTiltMovingPairing
import FengWangKac.BoltzmannIntegralAE

/-! # Lipschitz continuity and exact integration of the time dependent test -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped Topology ENNReal

namespace FengWangKac.Boltzmann

namespace Matching

variable {n : ℕ} {i j k l : Fin n}
variable {I J : Finset (Fin n)} {M M' : Finset (Fin n × Fin n)} {e e' : Fin n × Fin n}
variable {w v : Fin n × Fin n → ℝ} {p q r s t a b c C R D K L B : ℝ}
open Finset
variable {N m h₀ : ℕ} {u f g : Velocity → ℝ} {T H P Q : Pair → ℝ}
variable {X Y : Configuration n} {x y z : Velocity} {μ : Measure Velocity}
variable {M₀ d δ a₀ A τ ε B₀ : ℝ}
open Sums Sharp.Rosenthal
variable {M d₀ B₁ θ : ℝ} {F G : Configuration n → ℝ}

namespace Tilt
open Uniformization
variable {W W' W₀ : Rate} {γ ν₀ L₀ L₁ L₂ R₀ C₀ A₀ T₀ : ℝ} {β : ℝ → ℝ}
variable {V : Configuration n} {S : Set (Configuration n)}
variable {p₀ : Pair} {σ ω : Direction} {x₀ : State n}
variable {p₁ p₂ : Pair} {v₀ v₁ v₂ w₀ w₁ w₂ : Velocity} {b₀ : Angular}
variable {a₁ a₂ a₃ b₁ b₂ b₃ c₁ c₂ c₃ d₁ d₂ d₃ : ℝ}
open scoped InnerProductSpace NNReal
variable {φ ψ : ℝ → Configuration n → ℝ} {z₀ : State n} {Φ Ψ : Configuration n → ℝ}

namespace Moving

variable (h : Moving φ ψ t B)
include h

theorem pairing_lipschitz (hs : Sector S R) (hx : SectorLaw S x₀)
    (hn : 2 ≤ n) (hw : W.pair.Bounded D) :
    ∃ K : ℝ≥0, LipschitzOnWith K
      (fun r => expectation ((particleForm hn hw).flow r x₀) (φ r)) (Icc 0 t) := by
  let H := particleForm hn hw
  let Y := fun r => H.flow r x₀
  let Z := fun r => restrictTest S (φ r)
  let K := ‖H.op‖*‖x₀‖*‖hs.constant (B*t)‖ + ‖x₀‖*‖hs.constant B‖
  refine ⟨K.toNNReal,lipschitzOnWith_iff_norm_sub_le.mpr ?_⟩
  intro r hr s hu
  rw [← restrictTest_pairing hs (hx.flow hs hn hw hr.1) (h.test r hr),
    ← restrictTest_pairing hs (hx.flow hs hn hw hu.1) (h.test s hu),
    Real.norm_eq_abs,Real.norm_eq_abs]
  have he : ⟪Y r,Z r⟫_ℝ - ⟪Y s,Z s⟫_ℝ =
      ⟪Y r - Y s,Z r⟫_ℝ + ⟪Y s,Z r - Z s⟫_ℝ := by
    rw [inner_sub_left,inner_sub_right]
    ring
  change |⟪Y r,Z r⟫_ℝ - ⟪Y s,Z s⟫_ℝ| ≤ _
  rw [he]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal K) (abs_nonneg (r-s)))
  have hv := H.flow_sub x₀ hr.1 hu.1
  refine (abs_add_le _ _).trans ((add_le_add
    ((abs_real_inner_le_norm _ _).trans (mul_le_mul hv (h.restricted_bound hs hr)
      (norm_nonneg _) ((norm_nonneg _).trans hv)))
    ((abs_real_inner_le_norm _ _).trans (mul_le_mul (H.contraction hu.1 x₀)
      (h.restricted_sub hs hr hu) (norm_nonneg _) (norm_nonneg _)))).trans_eq ?_)
  unfold K
  ring

theorem balance (hs : Sector S R) (hx : SectorLaw S x₀)
    (hn : 2 ≤ n) (hw : W.pair.Bounded D) :
    let Y := fun u => (particleForm hn hw).flow u x₀
    let J := fun u => expectation (Y u) (master W (φ u)) + expectation (Y u) (ψ u)
    IntervalIntegrable J volume 0 t ∧
      (∫ u in (0:ℝ)..t, J u) = expectation (Y t) (φ t) := by
  intro Y J
  obtain ⟨_,hu⟩ := h.pairing_lipschitz hs hx hn hw
  have hd := integral_derivative_ae (g := J) h.time hu
    (Eventually.of_forall fun _ hr => h.pairing_derivative hs hx hn hw hr)
  simpa only [Y,expectation,h.start,mul_zero,integral_zero,sub_zero] using hd

end Moving

end Tilt

end Matching

end FengWangKac.Boltzmann
