import FengWangKac.BoltzmannGainDebit

/-! # Identification of conditional likelihoods with one- and two-label Lebesgue marginals -/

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

abbrev onlyVelocity : Configuration 1 ≃ᵐ Velocity :=
  MeasurableEquiv.funUnique (Fin 1) Velocity

theorem onlyVelocity_preserving : MeasurePreserving onlyVelocity :=
  volume_preserving_funUnique (Fin 1) Velocity

theorem profile_block {α : Type} [MeasureSpace α]
    (hp : EntropyPair F (tensorDensity f)) (hf : PositiveDensity f)
    (e : Fin k₀ ⊕ Fin m₀ ≃ Fin n) (d : Configuration k₀ ≃ᵐ α)
    (hd : MeasurePreserving d) {P : α → ℝ} (hi : Integrable P)
    (ht : ∀ (ι : Fin k₀ ↪ Fin n) (g : α → ℝ), Measurable g →
      (∫ V, F V * g (d (V ∘ ι))) = ∫ v, P v * g v) :
    leftMarginal (F ∘ joinBlocks e) =ᵐ[volume] P ∘ d := by
  refine Integrable.ae_eq_of_forall_setIntegral_eq _ _ (hp.split hf e).left_pair.integrable_left
    (hd.integrable_comp_of_integrable hi) ?_
  intro U hU _
  let φ := U.indicator (fun _ => (1:ℝ))
  have hm : Measurable φ := measurable_const.indicator hU
  have hb (x) : ‖φ x‖ ≤ 1 := by by_cases hx : x ∈ U <;> simp [φ,hx]
  let ι := Function.Embedding.inl.trans e.toEmbedding
  have hu := ht ι (φ ∘ d.symm) (hm.comp d.symm.measurable)
  rw [← hd.integral_comp' (fun v => P v * (φ ∘ d.symm) v)] at hu
  simp only [Function.comp_apply,d.symm_apply_apply,mul_comm _ (φ _)] at hu
  have hh := (hp.left_marginal hf e φ hm hb).symm.trans hu
  have he (J : Configuration k₀ → ℝ) : (∫ x, φ x * J x) = ∫ x in U, J x := by
    rw [← integral_indicator hU]
    exact integral_congr_ae (ae_of_all _ fun x => by by_cases hx : x ∈ U <;> simp [φ,hx])
  exact (he _).symm.trans (hh.trans (he (P ∘ d)))

theorem Profile.single_block (h : Profile F hf g₁ g₂) (e : Fin 1 ⊕ Fin m₀ ≃ Fin n) :
    leftMarginal (F ∘ joinBlocks e) =ᵐ[volume] singleDensity f g₁ ∘ onlyVelocity := by
  apply profile_block h.particle hf e _ onlyVelocity_preserving h.single_int
  intro ι g hg
  exact (h.single_test (ι default) hg).2

theorem Profile.pair_block (h : Profile F hf g₁ g₂) (e : Fin 2 ⊕ Fin m₀ ≃ Fin n) :
    leftMarginal (F ∘ joinBlocks e) =ᵐ[volume] pairDensity f g₂ ∘ MeasurableEquiv.finTwoArrow := by
  apply profile_block h.particle hf e _ (volume_preserving_finTwoArrow _) h.pair_int
  intro ι g hg
  exact (h.pair_test (ι.injective.ne (by decide : (0 : Fin 2) ≠ 1)) hg).2

end FengWangKac.Boltzmann
