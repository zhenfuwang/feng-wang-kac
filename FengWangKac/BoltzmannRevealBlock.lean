import FengWangKac.BoltzmannProfileBlocks

/-! # Conditional likelihood ratios after observing one velocity -/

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
variable {g : ℝ → ℝ} {v w ξ η : Velocity}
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
variable {hf : PositiveDensity f} {g₁ : Velocity → ℝ} {g₂ : Pair → ℝ}
variable {B₁ B₂ B₃ κ₀ : ℝ} {r₀ r₁ r₂ r₃ : ℝ}
variable {N m₀ k₀ j₀ l₀ : ℕ} {U₁ : Configuration 1 → ℝ}
variable {Q : Configuration m₀ → ℝ}
variable {g₁' : Velocity → ℝ} {g₂' : Pair → ℝ}

theorem Profile.revealed_block (h : Profile F hf g₁ g₂) (e : Fin 1 ⊕ Fin m₀ ≃ Fin n)
    (hm : 1 ≤ m₀) :
    let J := F ∘ joinBlocks e
    ∀ᵐ x ∂volume, ∀ a b, Profile (conditional J x) hf a b →
      ∀ᵐ v ∂volume, pairDensity f g₂ (onlyVelocity x,v) / leftMarginal J x =
        singleDensity f a v := by
  intro J
  let d := splitAt hm
  let M := leftMarginal (F ∘ joinBlocks (extendBlock e d))
  let K := M ∘ joinBlocks (finSumFinEquiv (m := 1) (n := 1))
  have he : ∀ᵐ z ∂(volume : Measure (Configuration 1)).prod volume,
      K z = pairDensity f g₂ (onlyVelocity z.1,onlyVelocity z.2) := by
    have hp := (measurePreserving_joinBlocks (finSumFinEquiv (m := 1) (n := 1)))
    filter_upwards [hp.quasiMeasurePreserving.ae (h.pair_block (extendBlock e d))] with z hz
    exact hz
  filter_upwards [Measure.ae_ae_of_ae_prod he,nested_block h.particle hf e d]
    with x hx hy a b ha
  have hu : ∀ᵐ y ∂volume, pairDensity f g₂ (onlyVelocity x,onlyVelocity y) /
      leftMarginal J x = singleDensity f a (onlyVelocity y) := by
    filter_upwards [hx,ha.single_block d] with y h₁ h₂
    change leftMarginal K x = leftMarginal J x ∧
      conditional K x = leftMarginal (conditional J x ∘ joinBlocks d) at hy
    rw [← h₁,← hy.1]
    exact (congrFun hy.2 y).trans h₂
  filter_upwards [(onlyVelocity_preserving.symm _).quasiMeasurePreserving.ae hu] with v hv
  simpa only [MeasurableEquiv.apply_symm_apply] using hv

theorem Profile.revealed_ratio (h : Profile F hf g₁ g₂) (e : Fin 1 ⊕ Fin m₀ ≃ Fin n)
    (hm : 1 ≤ m₀) :
    let J := F ∘ joinBlocks e
    ∀ᵐ x ∂volume, 0 < leftMarginal J x → ∀ a b, Profile (conditional J x) hf a b →
      ∀ᵐ v ∂volume, g₂ (v,onlyVelocity x) = g₁ (onlyVelocity x) * a v := by
  intro J
  filter_upwards [h.revealed_block e hm,h.single_block e] with x hx hy hp a b ha
  filter_upwards [hx a b ha] with v hv
  let w := onlyVelocity x
  have he := (div_eq_iff hp.ne').mp hv
  change leftMarginal J x = f w * g₁ w at hy
  change f w * f v * g₂ (w,v) = f v * a v * leftMarginal J x at he
  rw [hy] at he
  rw [h.symm v (onlyVelocity x)]
  apply mul_left_cancel₀ (mul_pos (hf.pos w) (hf.pos v)).ne'
  exact he.trans (by unfold w; ring)

end FengWangKac.Boltzmann
