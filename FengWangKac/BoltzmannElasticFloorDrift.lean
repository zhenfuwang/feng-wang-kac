import FengWangKac.BoltzmannElasticFloorContact

/-! # Integrated loss with a measurable subset of the partner ball -/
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

variable {p q : Pair} {δ₀ R₀ C₀ C₁ κ : ℝ}
open Fisher.LocalCap
namespace Frozen

variable {F₀ : Velocity → ℝ} {U : Frame}
namespace Portion

theorem portion_drift (hb : PowerAngles b β ν₀ (π/2) l D) (hg : Charges b ν₀ G)
    (hu : ν₀ < 1) (hκ : 0 < κ) (hB : 1 ≤ B) (hγ : VerySoft γ) (hf : Density f)
    (hp : Probe r ψ) (hx : ∀ y, sample ψ f y ≤ sample ψ f x)
    (hZ : Z = sample ψ f x) (hZ' : 0 ≤ Z) (hX : X = 1+‖x‖)
    (hw : Reservoir f κ)
    (hc : ∀ y, ∀ a ≥ (1:ℝ), (∫ v in closedBall y (a*r), f v) ≤ B*a^3*Z)
    (hK : 1 ≤ K) (hA : 16*X*K ≤ A) (hL : 16*A ≤ L) (hlr : 16*L*r ≤ 1)
    (hP : (∫ w in (closedBall x (L*r))ᶜ, ‖x-w‖^(γ+ν₀)*f w) ≤ P)
    (hi : Integrable (fun e : Event => product f f e.1 * move ψ x e.1 e.2) (full b γ).law) :
    r^ν₀ * (∫ e in {e : Event | L*r < ‖x-e.1.2‖},
      product f f e.1 * move ψ x e.1 e.2 ∂(full b γ).law) ≤
      variationCost B G A L ν₀ * Z * P + κ/(8*X)^3*r^ν₀ *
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
  let E := (closedBall x (L*r))ᶜ
  have h₅ : IntegrableOn (beam b (K*r) X (aim r f x) x) E := h₂.integrableOn
  have h₆ : IntegrableOn (removed f κ l ν₀ K r Z x) E := h₃.integrableOn
  have hb' := price_nn hB hg.size hA' hL ν₀
  have hn := setIntegral_le_integral (s := E) h₂
    (ae_of_all _ fun _ => beam_nn (fun z => (aim_mem hf r x z).1) _ _ _ _ _)
  rw [outer_eq hi,← integral_const_mul]
  refine (integral_mono_ae (h₄.integrableOn.const_mul _) ((h₁.const_mul
    (variationCost B G A L ν₀ * Z)).add ((h₅.sub h₆).const_mul (κ/(8*X)^3*r^ν₀))) ?_).trans ?_
  · filter_upwards [ae_restrict_mem measurableSet_closedBall.compl] with w he
    rw [mem_compl_iff,mem_closedBall,dist_comm,dist_eq_norm,not_le] at he
    exact contact_portion hb hg hγ hf hp hx hZ hZ' hX hκ hB hc hK hA hL ht he.le
  simp only [Pi.add_apply]
  rw [integral_add (h₁.const_mul _) ((h₅.sub h₆).const_mul _),integral_const_mul,
    integral_const_mul]
  simp only [Pi.sub_apply]
  rw [integral_sub h₅ h₆]
  have hneg := removed_bound hf hw hb.lower_pos hlr' hs hZ' ν₀ x
  exact add_le_add (mul_le_mul_of_nonneg_left hP (by positivity))
    (mul_le_mul_of_nonneg_left
      (sub_le_sub (hn.trans (beam_price hg hf hr hX' hK x)) hneg) (by positivity))

end Portion
end Frozen
end LocalMass
end FengWangKac.Boltzmann.Continuation.Viscosity
