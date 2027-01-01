import FengWangKac.BoltzmannElasticFloorDrift

/-! # Far-field dissipation from a lower bound on an occupied volume fraction -/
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

def Estimate (b : Angular) (ν₀ κ B c C : ℝ) : Prop :=
  ∀ {γ : ℝ} {f ψ : Velocity → ℝ} {x : Velocity} {X Z K A L r P : ℝ},
    VerySoft γ → Density f → Probe r ψ →
    (∀ y, sample ψ f y ≤ sample ψ f x) →
    Z = sample ψ f x → 0 ≤ Z → X = 1+‖x‖ →
    (Reservoir f κ) →
    (∀ y, ∀ a ≥ (1:ℝ), (∫ v in closedBall y (a*r), f v) ≤ B*a^3*Z) →
    1 ≤ K → 16*X*K ≤ A → 16*A ≤ L → 16*L*r ≤ 1 →
    (∫ w in (closedBall x (L*r))ᶜ, ‖x-w‖^(γ+ν₀)*f w) ≤ P →
    Integrable (fun e : Event => product f f e.1 * move ψ x e.1 e.2) (full b γ).law →
    r^ν₀ * (∫ e in {e : Event | L*r < ‖x-e.1.2‖},
      product f f e.1 * move ψ x e.1 e.2 ∂(full b γ).law) +
      c/X^3 * K^(-ν₀)*Z ≤ C*(A^5/L+A^(-ν₀))*Z*P +
        C*K^(-3-ν₀)*(∫ v in closedBall x (32*X*K*r), f v)

theorem rescale_portion (hX : 1 ≤ X) (hK : 1 ≤ K) (hr : 0 < r) (κ G W ν₀ Z l : ℝ) :
    κ/(8*X)^3*r^ν₀ * (G*(K*r)^(-ν₀)*(blurCharge/K^3*W) -
      negative l ν₀/2*(K*r)^(-ν₀)*Z) =
    (κ/8^3*G*blurCharge)/X^3 * K^(-3-ν₀)*W -
      (κ/8^3*(negative l ν₀/2))/X^3 * K^(-ν₀)*Z := by
  have hk := zero_lt_one.trans_le hK
  have hx := zero_lt_one.trans_le hX
  rw [Real.mul_rpow hk.le hr.le,Real.rpow_neg hr.le,sub_eq_add_neg (-3:ℝ),
    Real.rpow_add hk,Real.rpow_neg hk.le,Real.rpow_neg hk.le,Real.rpow_ofNat]
  field_simp

/-- The reserve dissipates a multiple of the maximum with a polynomial
velocity loss. Its return term samples only a larger ball and gains the
full inverse cube of the angular separation. -/
theorem estimate (hb : PowerAngles b β ν₀ (π/2) l D) (hu : ν₀ < 1)
    (hκ : 0 < κ) (hB : 1 ≤ B) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ Estimate b ν₀ κ B c C := by
  obtain ⟨G,hg⟩ := charges hb hu
  let F := 10000000*B*G
  let H := κ/8^3*G*blurCharge
  have hG := hg.size
  have hn := negative_pos hb.lower_pos ν₀
  have hp := blur_pos
  have hF : 0 ≤ F := by unfold F; positivity
  have hH : 0 < H := by unfold H; positivity
  refine ⟨κ/8^3*(negative l ν₀/2),F+H,by positivity,by positivity,?_⟩
  intro γ f ψ x X Z K A L r P hγ hf hψ hx hZ hZ' hX hw hc hK hA hL hlr hP hi
  have hr := hψ.radius
  have hX' : 1 ≤ X := by rw [hX]; exact le_add_of_nonneg_right (norm_nonneg _)
  have ha : 0 < A := by linarith [one_le_mul_of_one_le_of_one_le hX' hK]
  have hl : 0 < L := by linarith
  have hp' : 0 ≤ P := le_trans (integral_nonneg fun w =>
    mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (hf.nonneg w)) hP
  have hj := portion_drift hb hg hu hκ hB hγ hf hψ hx hZ hZ' hX hw hc hK hA hL hlr hP hi
  rw [rescale_portion hX' hK hr,← add_sub_assoc] at hj
  refine (le_sub_iff_add_le.mp hj).trans (add_le_add ?_ ?_)
  · unfold variationCost
    have hh : 10000000*B*G ≤ F+H := le_add_of_nonneg_right hH.le
    gcongr
  have hh : H/X^3 ≤ F+H :=
    (div_le_self hH.le (one_le_pow₀ hX')).trans (le_add_of_nonneg_left hF)
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hh (by positivity)) (integral_nonneg hf.nonneg)

end Portion
end Frozen
end LocalMass
end FengWangKac.Boltzmann.Continuation.Viscosity
