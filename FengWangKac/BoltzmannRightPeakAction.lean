import FengWangKac.BoltzmannRightPeakBudget

/-! # Finite total mismatch and absolute integrability on almost every slice -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace RightPeak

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
variable {P₂ : Powers γ ν₀ A}

open Fisher

theorem charge_meas (b : Angular) (γ : ℝ) (hu : Measurable (Function.uncurry u)) :
    Measurable (fun t => charge b γ (u t)) := by
  haveI : SFinite (full b γ).law := by
    change SFinite (full b γ).pair.law
    infer_instance
  have hm (P : Event → Pair) (hP : Measurable P) :
      Measurable (fun z : ℝ × Event => product (u z.1) (u z.1) (P z.2)) :=
    (hu.comp (measurable_fst.prodMk ((hP.comp measurable_snd).fst))).mul
      (hu.comp (measurable_fst.prodMk ((hP.comp measurable_snd).snd)))
  have h₁ := hm before measurable_fst
  have h₂ := hm after continuous_outgoing.measurable
  have hs : Measurable (fun z : ℝ × Event => speed z.2.1) :=
    continuous_speed.measurable.comp measurable_snd.fst
  have hj : Measurable (fun z : ℝ × Event => remainder 1 (u z.1) z.2) :=
    ((measurable_const.div hs).pow_const (2:ℕ)).mul
      (((h₁.sub h₂).pow_const (2:ℕ)).div (h₁.add h₂))
  exact hj.ennreal_ofReal.lintegral_prod_right' (ν := (full b γ).law)

structure Action (b : Angular) (γ : ℝ) (u : ℝ → Velocity → ℝ) : Prop where
  integrable : IntegrableOn (fun t => Mismatch.diss b γ (u t)) (Ioi 0)
  slices : ∀ᵐ t ∂volume.restrict (Ioi 0), Integrable (remainder 1 (u t)) (full b γ).law

theorem action (hl : S.Limit φ u) (hf : ∀ t ≥ 0, PositiveDensity (u t))
    (hg : SphereGap (unfolded b) Λ) (hd : γ^2 < 4*Λ) : Action b γ u := by
  obtain ⟨κ,hk,h⟩ := margin S hg hd
  have hm := charge_meas b γ hl.joint
  have hi := ((infinite_time hm (fun _ => paid hl hf h hk)).trans_lt
    ENNReal.ofReal_lt_top).ne
  have hs : ∀ᵐ t ∂volume.restrict (Ioi 0), Integrable (remainder 1 (u t)) (full b γ).law := by
    filter_upwards [ae_lt_top hm hi,ae_restrict_mem measurableSet_Ioi] with t ht ht'
    exact ⟨(Mismatch.measurable (hl.density t (le_of_lt ht')).measurable 1).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (ae_of_all _ (remainder_nonneg (hf t (le_of_lt ht')) 1))).mpr ht⟩
  refine ⟨(integrable_toReal_of_lintegral_ne_top hm.aemeasurable hi).congr ?_,hs⟩
  filter_upwards [hs,ae_restrict_mem measurableSet_Ioi] with t ht h₀
  have hp := hf t (le_of_lt h₀)
  change (charge b γ (u t)).toReal = _
  unfold charge
  rw [← ofReal_integral_eq_lintegral_ofReal ht (ae_of_all _ (remainder_nonneg hp 1))]
  exact ENNReal.toReal_ofReal (Mismatch.diss_nonneg _ _ hp)

end RightPeak
end FengWangKac.Boltzmann.Continuation.Viscosity
