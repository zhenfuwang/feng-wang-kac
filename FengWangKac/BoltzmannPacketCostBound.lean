import FengWangKac.BoltzmannPacketCostRows
import FengWangKac.BoltzmannInformationBound

/-! # Finiteness of the ordinary gain cost on compact energy sets -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann


variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {F G : Configuration n → ℝ}
variable {b : Angular} {f : Velocity → ℝ} {u : ℝ → Velocity → ℝ}
variable {γ L M K R D t s c C a A T : ℝ} {B τ r l δ θ : ℝ} {x y : State n}
variable {S : Set (Configuration n)}
open scoped ENNReal
variable {p : Pair} {σ ω : Direction} {V Ξ : Configuration n} {ε : ℝ}
variable {g : Velocity → ℝ} {v w ξ η : Velocity}
variable {μ : Measure Velocity} {ν : Measure Velocity} {ρ : ℝ} {I : Finset (Fin n)}
open JointEntropyPair Sharp
variable {P : Velocity → ℝ} {B' : ℝ}
variable {e : Direction} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {π₀ : Measure Pair} {φ : Velocity → E}
variable {m d₀ ρ₀ : ℝ} {U : Velocity → ℝ}
variable {d e' : Direction} {z : Velocity}
variable {q : Velocity → ℝ} {φ₁ φ₂ : Velocity → ℂ}
variable {b₁ b₂ b₃ : Angular} {ψ : Velocity → ℝ}
variable {H : Velocity → ℝ} {x₁ y₁ : ℝ}
variable {α ν₀ β₀ μ₀ θ₀ a₀ b₀ : ℝ} {β : ℝ → ℝ}
variable {h : Velocity → ℝ} {p' : Pair}
open Sums
open Sharp.Rosenthal
variable {Z Y : Configuration n → ℝ} {B₀ : ℝ} {J : Pair → ℝ}
variable {ζ : Fin n → Fin n → Configuration n → ℝ}
variable {rate source : ℝ → ℝ}
variable {Φ Ψ : Configuration n → ℝ} {U₀ D₀ M₀ R₀ K₁ K₂ : ℝ}
variable {χ ψ₀ : Pair → ℝ} {e₀ : ℝ} {ζ₀ : Direction → ℝ}
variable {U' V' a' b' c' d' : Configuration n}
variable {P₁ P₂ : Pair → ℝ} {A₁ A₂ : Set Pair} {T₁ T₂ : ℝ} {x₀ y₀ z₀ : Velocity}
open scoped ContDiff
variable {H₁ H₂ H₃ : Set Velocity} {A₃ A₄ : Set Pair}

namespace Packets
open Matching
variable {j₀ k₀ : ℕ} {ε₀ δ₀ : ℝ}
open InformationTheory
variable {π₁ : ℕ → ℝ → Measure Velocity} {X : ∀ n, 2 ≤ n → ℝ → State n}
variable {U₁ U₂ : Set ℝ} {S₁ S₂ : Set Direction}
variable {μ₁ μ₂ μ₃ μ₄ : Measure Velocity} {G₁ G₂ : Pair → ℝ} {A₀ : ℝ}
variable {curve : ℝ → Measure Velocity}
open Uniformization
variable {k₁ k₂ k₃ D₁ D₂ D₃ Q₀ P₀ γ₀ A₅ A₆ L₅ L₆ M₅ M₆ : ℝ}
variable {π₀' : Measure Pair} {m₀ : ℝ → ℝ} {S₃ S₄ : Set Pair}
variable {F₁ F₂ : Pair → ℝ} {v₁ v₂ : Velocity} {P' : Set Velocity}
variable {d₁ d₂ d₃ Q₁ Q₂ : ℝ}

open Metric Tilt

theorem pair_rows (hm : Measurable J) (hp : ∀ p, 0 ≤ J p)
    (hc : ∀ v, Expected volume (fun w => J (v,w)) (h v)) (he : Expected volume h C) :
    Expected volume J C := by
  have hv := pair_columns (hm.comp measurable_swap) (fun _ => hp _) hc he
  have hi : Integrable (J ∘ Prod.swap) (volume.prod volume) := hv.integrable
  refine ⟨integrable_swap_iff.mp hi,?_⟩
  change (∫ p, J p ∂volume.prod volume) ≤ C
  rw [← integral_prod_swap]
  exact hv.le

def compactPrice (L B c A R : ℝ) :=
  volume.real (closedBall (0:Velocity) R) * (L*B^2/gaussianFloor c A R)

theorem compact_cost (hw : W.pair.Bounded L) (hf : PositiveDensity f) (hm : Measurable f)
    (hu : ∀ v, ‖f v‖ ≤ B) (hR : 0 ≤ R) (hc : 0 < c) (ha : 0 < A)
    (hl : ∀ᵐ w : Velocity, bell c A w ≤ f w) :
    Expected volume (gainQuotient W f R) (compactPrice L B c A R) := by
  have hd : 0 < gaussianFloor c A R := mul_pos hc (exp_pos _)
  have he : ∀ᵐ w : Velocity, ‖w‖ ≤ R → gaussianFloor c A R ≤ f w := by
    filter_upwards [hl] with w hw' h
    refine le_trans ?_ hw'
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr
      (mul_le_mul_of_nonpos_left (pow_le_pow_left₀ (norm_nonneg _) h 2) (by linarith))) hc.le
  refine pair_rows (measurable_gainQuotient W hm R) (gainQuotient_nonneg W hf R)
    (quotient_row hw hf hm hu hR hd he) ⟨?_,?_⟩
  · exact (integrable_indicator_iff measurableSet_closedBall).mpr
      (integrableOn_const measure_closedBall_lt_top.ne)
  rw [integral_indicator measurableSet_closedBall,setIntegral_const,smul_eq_mul]
  exact le_rfl

theorem compact_reference_cost (hw : W.pair.Bounded L)
    (hs : ShortReference u T c A) (hm : Measurable (u t)) (hB : ∀ v, ‖u t v‖ ≤ B)
    (hR : 0 ≤ R) (ht : t ∈ Icc 0 T) :
    information W (u t) R = ENNReal.ofReal (gainInformation W (u t) R) ∧
    gainInformation W (u t) R ≤ compactPrice L B c A R := by
  have hf := hs.density t ht
  have hx := compact_cost hw hf hm hB hR hs.amplitude hs.exponent (hs.lower t ht)
  exact ⟨information_real hw hf hm hx.integrable,hx.le⟩

end Packets

end FengWangKac.Boltzmann
