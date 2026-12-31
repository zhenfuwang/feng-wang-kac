import FengWangKac.BoltzmannRightCostBurst
import FengWangKac.BoltzmannSliceBoundCriterion

/-! # Closed potential bounds along moving times in the approximating sequence -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace RightCost
open MassTime
open RightPeak CapMass LocalMass

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

variable {A₀ a₀ X Y Z J N F H G ρ₀ θ z₀ d₀ ξ π₀ k μ₀ γ' W : ℝ}
variable {z y h h₀ y' v' w' x' : Velocity} {ψ χ ψ' : Velocity → ℝ}
variable {σ e σ₀ e₀ : Direction}
variable {p : Pair} {ε₀ ι ϵ κ ν : ℝ}
variable {j q θ₀ h₁ P₀ c₀ C₀ ρ₁ ρ₂ η₀ μ₀ r₀ m₀ d₁ δ₀ σ₁ σ₂ : ℝ}
variable {B₀ D₀ X₀ K₀ s₀ t₀ T₀ τ₀ b₀ ℓ α₀ : ℝ}
variable {n₀ n₁ : ℕ}
open Partial Comparison
variable {b' : Angular} {γ₂ τ₁ Y₀ Z₀ j₀ : ℝ}
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {F₁ G₁ : Ω → ℝ}
variable {p₁ p₂ α₁ θ₁ J₁ K₁ M₁ q₁ h δ₁ z₁ z₂ : ℝ} {Z₁ : ℝ → ℝ}
variable {χ η₁ a₁ ℓ z₀' X₁ J₂ θ₂ ι₁ ι₂ P₁ : ℝ} {ξ₁ : Velocity}
open Partial.Smoothing
variable {P₂ : RightPeak.Powers γ ν₀ A}
variable {P₃ : ℕ → ℝ} {d₂ b₁ V W₁ E Q Y₁ K₂ L₀ L₁ : ℝ}
variable {F₂ : ℝ → ℝ} {z₂ β₁' σ₁' γ₃ : ℝ}

open WeightedPotentials LocalMass.Kato LocalMass.Kato.InteriorTrace

theorem bounded_slices (S : Scheme b γ f) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hu : ν₀ < 1) (hδ : 0 < δ) (he : δ < ν₀)
    (T : ℝ) (hB : 0 ≤ B) (j : ℕ) :
    ∃ K > (0:ℝ), ∀ n, ∀ t ∈ Icc 0 T, S.dissipation n t ≤ B →
      Inverse (S.path n t) (2+δ) j K := by
  obtain ⟨k,hk⟩ := WeightedPotentials.order j ((div_lt_one hb.exponent.1).mpr he)
  obtain ⟨K,hK,hh⟩ := inverse_scheme S (j+k) T
  obtain ⟨R,hR,hr⟩ := S.riesz hb hu
  have h₁ : 1 ≤ 1+B := le_add_of_nonneg_right hB
  refine ⟨(1+B)^(δ/ν₀)*(K+2^22*R),by positivity,fun n t ht hc x => ?_⟩
  have hp := S.positive n ht.1
  obtain ⟨_,_,_,_,_,hx⟩ := S.slice n ht.1
  have hf := hx.continuous.measurable
  have hw := (hr n t ht.1 _ (bracket_ge_one x) x (norm_le_bracket _)).2.trans
    (mul_le_mul_of_nonneg_left (add_le_add_left hc 1)
      (mul_nonneg hR.le (pow_nonneg (bracket_pos x).le 22)))
  have hm (α) (ha : 0 < α) : weightedMass (S.path n t) x α =
      fun v => ‖v-x‖^(-α) * base (S.path n t) x v := funext (mass_eq ha _ _)
  rw [hm _ hb.exponent.1] at hw
  have hi := WeightedPotentials.interpolation hb.exponent.1 hδ he h₁ hk
    (by unfold base; fun_prop : Measurable (base (S.path n t) x))
    (fun v => mul_nonneg (inv_nonneg.mpr (sq_nonneg _)) (hp.pos v).le) (hh n t ht x) hw
  rw [← show (fun v => bracket v^j * weightedMass (S.path n t) x δ v) =
      (fun v => bracket v^j * (‖v-x‖^(-δ) * base (S.path n t) x v)) by rw [hm δ hδ]] at hi
  change Expected volume (fun v => bracket v^j*S.path n t v * ‖v-x‖^(-(2+δ))) _
  simpa only [weightedMass,mul_assoc] using hi

theorem moving_limit (hl : S.Limit φ u) (hs : 0 ≤ s) {m : ℕ → ℕ} {τ : ℕ → ℝ}
    (hm : Tendsto m atTop atTop) (ht : Tendsto τ atTop (𝓝 s)) (hp : ∀ i, 0 ≤ τ i) :
    Tendsto (fun i => velocityL1 (S.path (φ (m i)) (τ i)) (u s)) atTop (𝓝 0) := by
  have hx : Tendsto (fun i => S.modulus * |τ i - s|) atTop (𝓝 0) := by
    simpa using ((ht.sub_const s).abs.const_mul S.modulus)
  refine squeeze_zero (fun i => velocityL1_nonneg _ _) (fun i => ?_)
    (show Tendsto (fun i => S.modulus * |τ i - s| +
      velocityL1 (S.path (φ (m i)) s) (u s)) atTop (𝓝 0) by
        simpa [Function.comp_def] using hx.add ((hl.strong s hs).comp hm))
  let n := φ (m i)
  have hh := dist_triangle (embed (S.path n (τ i))) (embed (S.path n s)) (embed (u s))
  have hi := (S.positive n (hp i)).integrable
  have hj := (S.positive n hs).integrable
  have hk := (hl.density s hs).integrable
  rw [dist_embed hi hk,dist_embed hi hj,dist_embed hj hk] at hh
  exact hh.trans (add_le_add_right (S.lipschitz n (hp i) hs) _)

theorem close_inverse (hl : S.Limit φ u) (hs : 0 ≤ s) {m : ℕ → ℕ} {τ : ℕ → ℝ}
    (hm : Tendsto m atTop atTop) (ht : Tendsto τ atTop (𝓝 s)) (hp : ∀ i, 0 ≤ τ i)
    (hh : ∀ i, Inverse (S.path (φ (m i)) (τ i)) κ n K) :
    Inverse (u s) κ n K := by
  obtain ⟨ψ,_,ha⟩ := extract_ae (fun i => (S.positive (φ (m i)) (hp i)).integrable)
    (hl.density s hs).integrable (moving_limit hl hs hm ht hp)
  intro x
  refine expected_limit (fun i => hh (ψ i) x) ?_ ?_
  · intro i v
    exact mul_nonneg (mul_nonneg (pow_nonneg (bracket_pos v).le _)
      ((S.positive _ (hp (ψ i))).pos v).le) (Real.rpow_nonneg (norm_nonneg _) _)
  exact ha.mono fun v hv => (hv.const_mul (bracket v^n)).mul_const _

end RightCost
end FengWangKac.Boltzmann.Continuation.Viscosity
