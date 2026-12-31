import FengWangKac.BoltzmannHSEagPair

/-! # Unsymmetrized weak form of the signed strong collision flux -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace LocalMass

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

variable {A₀ a₀ X Y Z J N F H G ρ₀ θ z₀ d₀ ξ π₀ k μ γ' W : ℝ}
variable {z y h h₀ y' v' w' x' : Velocity} {ψ χ ψ' : Velocity → ℝ}
variable {σ e σ₀ e₀ : Direction}

variable {p q : Pair} {δ₀ R₀ C₀ C₁ κ₀ : ℝ}
open Fisher.LocalCap

theorem balance {W : Rate} {F H : Pair → Pair → ℝ}
    (hi : Integrable (fun a => F (before a) (after a)) W.law)
    (hj : Integrable (fun a => H (before a) (after a)) W.law)
    (h : ∀ p q, F q p - H q p = -(F p q-H p q)) :
    (∫ a, F (before a) (after a) ∂W.law) = ∫ a, H (before a) (after a) ∂W.law := by
  have hh := W.reverse_integral (fun p q => F p q - H p q)
  have he : (fun a => F (after a) (before a) - H (after a) (before a)) =
      fun a => -(F (before a) (after a) - H (before a) (after a)) :=
    funext fun _ => h _ _
  rw [he,integral_neg,integral_sub hi hj] at hh
  linarith

theorem event_balance (hb : Charges b ν₀ G) (hγ : γ = -2-2*ν₀)
    (hf : Slice f ν₀ X B P) (hp : Probe r ψ) (x : Velocity)
    (hi : Integrable (Viscosity.difference f) (full b γ).law) :
    (∫ v, ψ (v-x) * flux b γ f v) = ∫ a, eventsTest b γ ψ f x a ∂events := by
  let W := full b γ
  let F := fun p q : Pair => ψ (p.1-x)*(product f f q-product f f p)
  let H := fun p q : Pair => product f f p*(ψ (q.1-x)-ψ (p.1-x))
  have hm : Measurable (fun v => ψ (v-x)) := hp.cont.measurable.comp (measurable_id.sub measurable_const)
  have hu (v) : ‖ψ (v-x)‖ ≤ 1 := (Real.norm_eq_abs _).trans_le (hp.bound _)
  have ha : Measurable (fun a : Event => ψ ((before a).1-x)) := hm.comp measurable_fst.fst
  have hF : Integrable (fun a => F (before a) (after a)) W.law :=
    hi.bdd_mul ha.aestronglyMeasurable ⟨1,fun _ => hu _⟩
  have he : (fun a => W a * H (before a) (after a)) = eventsTest b γ ψ f x := by
    funext a
    rw [eventsTest,action_eq]
    change W a * (product f f (before a) * move ψ x a.1 a.2) =
      product f f (before a) * (W a * move ψ x a.1 a.2)
    exact mul_left_comm _ _ _
  have hH : Integrable (fun a => H (before a) (after a)) W.law :=
    W.pair.law_integrable.mpr (he.symm ▸ eventsTest_int hb hγ hf hp x)
  rw [flux_eq,collision_test hi hm hu,← he]
  have h₁ : (∫ a, F (before a) (after a) ∂W.law) =
      ∫ a, W a * F (before a) (after a) ∂events := W.pair.law_integral _
  have h₂ : (∫ a, H (before a) (after a) ∂W.law) =
      ∫ a, W a * H (before a) (after a) ∂events := W.pair.law_integral _
  exact h₁.symm.trans ((balance hF hH (fun p q => by unfold F H; ring)).trans h₂)

theorem weak_formula (hb : Charges b ν₀ G) (hγ : γ = -2-2*ν₀)
    (hf : Slice f ν₀ X B P) (hp : Probe r ψ) (x : Velocity)
    (hi : Integrable (Viscosity.difference f) (full b γ).law) :
    (∫ v, ψ (v-x) * flux b γ f v) = ∫ p, tested b γ ψ f x p := by
  rw [event_balance hb hγ hf hp x hi,integral_prod _ (eventsTest_int hb hγ hf hp x)]
  exact integral_congr_ae (ae_of_all _ fun p => (tested_eq b γ ψ f x p).symm)

end LocalMass
end FengWangKac.Boltzmann.Continuation.Viscosity
