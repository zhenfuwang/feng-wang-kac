import FengWangKac.BoltzmannHSUqFamily

/-! # Uniform collision estimates on regular time windows -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Continuation.Partial.Smoothing
open Appendix Appendix.ClassicalUpgrade Appendix.ClassicalUpgrade.HigherOrder
open Appendix.ClassicalUpgrade.HigherOrder.Spacetime
open Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime

variable {v w x y z ξ η ξ' η' : Velocity} {f g : Velocity → ℝ}
variable {u : ℝ → Velocity → ℝ} {H J : ℝ → ℝ}
variable {A B C D E K L M R T a c m r t s δ ε ρ τ γ : ℝ}
variable {ν₀ l : ℝ} {β : ℝ → ℝ} {b : Angular} {X : Spin}
variable {p q p' q' : ℝ}

variable {h α μ σ : ℝ}

open Decay
variable {n k j i : ℕ} {d : ℕ} {X₀ : Frame} {u₀ : Velocity}
variable {xs ys zs : List Velocity}

variable {u' w₁ w₂ : ℝ → Velocity → ℝ} {f₁ f₂ g₁ g₂ : Velocity → ℝ}
variable {L₁ L₂ M₁ M₂ : ℝ} {I : Set ℝ}
variable {φ : ℕ → ℕ} {S : Viscosity.Scheme b γ f}
variable {seq : ℕ → Velocity → ℝ} {flows : ℕ → ℝ → Velocity → ℝ}
def rates (S : Scheme b γ f) (φ : ℕ → ℕ) (n : ℕ) :=
  op (S.law (φ n)) (Viscosity.exponent γ (φ n)) (S.path (φ n)) (S.path (φ n))

theorem fee_bound (S : Scheme b γ f) (k d n : ℕ) :
    fee (S.law n) (Viscosity.exponent γ n) k d ≤
      10*(b.betaTwo + S.extra.betaTwo)*Decay.mass k γ*(2^(2*k)+1)^d := by
  have hh := integral_mono (S.kinetic n).localPower_integrable S.soft.localPower_integrable
    (Stability.local_le (S.kinetic n) (exponent_range S.below n).1.le)
  have hs : (S.law n).betaTwo ≤ b.betaTwo + S.extra.betaTwo := by
    rw [(S.adds n).second]
    exact add_le_add le_rfl (mul_le_of_le_one_left S.extra.second_pos.le (S.range n).2)
  have hp := Decay.mass_nonneg k (Viscosity.exponent γ n)
  have hb := b.second_pos
  have he := S.extra.second_pos
  unfold fee Decay.price
  exact mul_le_mul_of_nonneg_right (mul_le_mul (by gcongr) (add_le_add le_rfl hh)
    hp (by positivity)) (by positivity)

theorem RegularFamily.rate_bounds (h : RegularFamily I (S.path ∘ φ)) : RegularFamily I (rates S φ) := by
  intro k d
  obtain ⟨M,hM,hm⟩ := h (2*(k+4)) (d+2)
  let R := 10*(b.betaTwo + S.extra.betaTwo)*Decay.mass (k+4) γ*(2^(2*(k+4))+1)^d
  have hR : 0 ≤ R := (fee_nonneg _ _ _ _).trans (fee_bound S (k+4) d 0)
  refine ⟨M*M*R,by positivity,fun n t ht => ?_⟩
  exact ((hm n t ht).bilinear (hm n t ht) (S.first_law (φ n)).folded (S.kinetic (φ n))
    (by omega)).mono (by omega) le_rfl (mul_le_mul_of_nonneg_left
      (fee_bound S (k+4) d (φ n)) (mul_nonneg hM hM))

theorem RegularFamily.fixed (h : RegularFamily I flows) (hb : b.Folded) (hγ : VerySoft γ) :
    RegularFamily I (fun n => op b γ (flows n) (flows n)) := by
  intro k d
  obtain ⟨M,hM,hm⟩ := h (2*(k+4)) (d+2)
  refine ⟨_,mul_nonneg (mul_nonneg hM hM) (fee_nonneg b γ (k+4) d),fun n t ht => ?_⟩
  exact ((hm n t ht).bilinear (hm n t ht) hb hγ (by omega)).mono (by omega) le_rfl le_rfl

theorem RegularFamily.error (h : RegularFamily I (S.path ∘ φ)) (hi : I ⊆ Ici 0)
    (hu : S.Limit φ u) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ t ∈ I, ∀ v,
      |rates S φ n t v - op b γ (S.path (φ n)) (S.path (φ n)) t v| ≤ ε := by
  obtain ⟨M,hM,hm⟩ := h.rate_bounds 4 2
  obtain ⟨L,hL,hl⟩ := h.fixed S.base.folded S.soft 4 2
  obtain ⟨A,_,ha⟩ := h (2*4) (0+2)
  obtain ⟨δ,hδ,hd⟩ := uniform_of_distance (add_nonneg hM hL) hε
  filter_upwards [hu.strict.tendsto_atTop.eventually (S.residual A hδ)] with n hn t ht
  exact hd (shape_sub (hm n t ht) (hl n t ht))
    (hn _ (ha n t ht).second (fun v => ((S.positive (φ n) (hi ht)).pos v).le))

end Continuation.Partial.Smoothing
end FengWangKac.Boltzmann
