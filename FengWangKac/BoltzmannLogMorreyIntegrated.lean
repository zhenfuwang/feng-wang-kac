import FengWangKac.BoltzmannLogMorreyBand

/-! # Localized far-field drift after discarding the poorly occupied set -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
open LocalMass
namespace LocalMass.Kato.InteriorTrace
open Frozen Fisher.LocalCap

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

variable {A₀ a₀ X Y Z J N F H G ρ₀ θ z₀ d₀ ξ π₀ k μ γ' W : ℝ}
variable {z y h h₀ y' v' w' x' : Velocity} {ψ χ ψ' : Velocity → ℝ}
variable {σ e σ₀ e₀ : Direction}
variable {p : Pair} {ε₀ ι ϵ κ ν : ℝ}
variable {Q N₀ R₀' H₀ θ₀' ξ₀ V E E₀ F₁ G₀ U₀ : ℝ}
variable {j q θ₀ h₁ P₀ c₀ C₀ ρ₁ ρ₂ η₀ μ₀ r₀ m₀ d₁ δ₀ σ₁ σ₂ : ℝ}
variable {B₀ D₀ X₀ K₀ s₀ t₀ T₀ τ₀ b₀ ℓ α₀ : ℝ}
variable {n₀ n₁ : ℕ}
variable {L₀ A₁ J₀ P₁ Y₀ b₁ u₀ H₁ H₂ H₃ δ₁ : ℝ}
variable {d₂ d₃ j₁ k₁ μ₁ μ₂ e₁ e₂ e₃ p₁ p₂ p₃ z₁ z₂ r₁ : ℝ}
namespace LogMorrey
open Frozen.Portion

theorem part_drift (hb : PowerAngles b β ν₀ (π/2) l D) (hg : Charges b ν₀ G)
    (hu : ν₀ < 1) (hκ : 0 < κ) (hγ : VerySoft γ) (hf : Density f)
    (hp : Probe r ψ)
    (hZ : Z = sample ψ f x) (hZ' : 0 ≤ Z) (hX : X = 1+‖x‖)
    (hw : Reservoir f κ)
    (hc : Allowance ψ f x r A Q H E U)
    (hK : 1 ≤ K) (hA : 16*X*K ≤ A) (hL : 16*A ≤ L) (hlr : 16*L*r ≤ 1)
    (hP : (∫ w in (closedBall x (L*r))ᶜ, ‖x-w‖^(γ+ν₀)*f w) ≤ P)
    (hi : Integrable (fun e : Event => product f f e.1 * move ψ x e.1 e.2) (full b γ).law) :
    r^ν₀ * (∫ e in {e : Event | L*r < ‖x-e.1.2‖},
      product f f e.1 * move ψ x e.1 e.2 ∂(full b γ).law) ≤
      fee G A L Q H E U ν₀ * P + κ/(8*X)^3*r^ν₀ *
        (G*(K*r)^(-ν₀) * (blurCharge/K^3 * (∫ v in closedBall x (32*X*K*r), f v)) -
          negative l ν₀ / 2 * (K*r)^(-ν₀)*Z) := by
  have hX' : 1 ≤ X := by rw [hX]; exact le_add_of_nonneg_right (norm_nonneg _)
  have hA' : 2 ≤ A := by linarith [one_le_mul_of_one_le_of_one_le hX' hK]
  have hr := hp.radius
  have hl : 0 < L := by linarith
  have hlr' : L*r < 1 := by linarith
  have hs : 0 < K*r := by positivity
  have ht : 2*(K*r) ≤ 1 := by
    have hh : 2*K ≤ 16*L := by nlinarith
    linarith only [hlr,mul_le_mul_of_nonneg_right hh hr.le]
  have h₁ := potential_int hf (mul_pos hl hr) (by linarith [hγ.2] : γ+ν₀ ≤ 0) x
  have h₂ := beam_int hg hs (aim_meas hf r x) (aim_mem hf r x) X x
  have h₃ := removed_int hf κ l ν₀ K r Z x
  have h₄ := outer_int hi
  let S₀ := (closedBall x (L*r))ᶜ
  have h₅ : IntegrableOn (beam b (K*r) X (aim r f x) x) S₀ := h₂.integrableOn
  have h₆ : IntegrableOn (Portion.removed f κ l ν₀ K r Z x) S₀ := h₃.integrableOn
  have hb' := hc.fee_nonneg hg.size hA' hL ν₀
  have hn := setIntegral_le_integral (s := S₀) h₂
    (ae_of_all _ fun _ => beam_nn (fun z => (aim_mem hf r x z).1) _ _ _ _ _)
  rw [Frozen.outer_eq hi,← integral_const_mul]
  refine (integral_mono_ae (h₄.integrableOn.const_mul _) ((h₁.const_mul
    (fee G A L Q H E U ν₀)).add ((h₅.sub h₆).const_mul (κ/(8*X)^3*r^ν₀))) ?_).trans ?_
  · filter_upwards [ae_restrict_mem measurableSet_closedBall.compl] with w he
    rw [mem_compl_iff,mem_closedBall,dist_comm,dist_eq_norm,not_le] at he
    exact part_bound hb hg hγ hf hp hZ hZ' hX hκ hc hK hA hL ht he.le
  simp only [Pi.add_apply]
  rw [integral_add (h₁.const_mul _) ((h₅.sub h₆).const_mul _),integral_const_mul,
    integral_const_mul]
  simp only [Pi.sub_apply]
  rw [integral_sub h₅ h₆]
  have hneg := removed_bound hf hw hb.lower_pos hlr' hs hZ' ν₀ x
  exact add_le_add (mul_le_mul_of_nonneg_left hP (by positivity))
    (mul_le_mul_of_nonneg_left
      (sub_le_sub (hn.trans (beam_price hg hf hr hX' hK x)) hneg) (by positivity))

theorem part_far (hb : PowerAngles b β ν₀ (π/2) l D) (hg : Charges b ν₀ G)
    (hu : ν₀ < 1) (hκ : 0 < κ) (hγ : VerySoft γ) (hf : Density f)
    (hp : Probe r ψ)
    (hZ : Z = sample ψ f x) (hZ' : 0 ≤ Z) (hX : X = 1+‖x‖)
    (hw : Reservoir f κ)
    (hc : Allowance ψ f x r A Q H E U)
    (hK : 1 ≤ K) (hA : 16*X*K ≤ A) (hL : 16*A ≤ L) (hlr : 16*L*r ≤ 1)
    (hW : (∫ v in closedBall x (32*X*K*r), f v) ≤ 2*E)
    (hP : (∫ w in (closedBall x (L*r))ᶜ, ‖x-w‖^(γ+ν₀)*f w) ≤ P)
    (hi : Integrable (fun e : Event => product f f e.1 * move ψ x e.1 e.2) (full b γ).law) :
    r^ν₀ * (∫ e in {e : Event | L*r < ‖x-e.1.2‖},
      product f f e.1 * move ψ x e.1 e.2 ∂(full b γ).law) +
      (κ/8^3*negative (l/2) ν₀)/X^3 * K^(-ν₀) * Z ≤
      fee G A L Q H E U ν₀ * P + κ/8^3*G*blurCharge * K^(-3-ν₀) * (2*E) := by
  have hX' : 1 ≤ X := by rw [hX]; exact le_add_of_nonneg_right (norm_nonneg _)
  have hj := part_drift hb hg hu hκ hγ hf hp hZ hZ' hX hw hc hK hA hL hlr hP hi
  have hhalf : negative l ν₀ / 2 = negative (l/2) ν₀ := by unfold negative bandFloor; ring
  rw [rescale_portion hX' hK hp.radius,hhalf,← add_sub_assoc] at hj
  refine (le_sub_iff_add_le.mp hj).trans (add_le_add le_rfl ?_)
  have hg' := hg.size
  have hp' := blur_pos
  have h₁ := div_le_self (show 0 ≤ κ/8^3*G*blurCharge by positivity) (one_le_pow₀ hX' (n := 3))
  exact mul_le_mul (mul_le_mul_of_nonneg_right h₁ (by positivity)) hW
    (integral_nonneg hf.nonneg) (by positivity)

end LogMorrey
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
