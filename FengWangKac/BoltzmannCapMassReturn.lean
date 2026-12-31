import FengWangKac.BoltzmannCapMassContact

/-! # Frozen angular dissipation at the current radius -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
open LocalMass
namespace CapMass

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

variable {A₀ a₀ X Y Z J N F H G ρ₀ θ z₀ d₀ ξ π₀ k μ γ' W : ℝ}
variable {z y h h₀ y' v' w' x' : Velocity} {ψ χ ψ' : Velocity → ℝ}
variable {σ e σ₀ e₀ : Direction}
variable {p : Pair} {ε₀ ι ϵ κ ν : ℝ}
open LocalMass.Interior
variable {j q θ₀ h₁ P₀ c₀ C₀ ρ₁ ρ₂ η₀ μ₀ r₀ m₀ d₁ δ₀ σ₁ σ₂ : ℝ}
variable {B₀ D₀ X₀ K₀ s₀ t₀ T₀ τ₀ b₀ ℓ α₀ : ℝ}
variable {n₀ n₁ : ℕ}

def LowerBall (f : Velocity → ℝ) (c₀ : ℝ) :=
  ∀ᵐ w ∂volume, ‖w‖ ≤ 10 → c₀ ≤ f w

theorem far_contact (hi : Integrable (test f x (a*ρ)) (full b γ).law)
    (hf : Density f) (hγ : VerySoft γ) (he : κ = -(γ+ν₀))
    (hκ : 0 < κ) (hj : κ < j)
    (ha : a ∈ Ioc (0:ℝ) 1) (hp : Placement ρ R K A L Y)
    (hs : Scales f a κ j R) (hx : AtPeak f (a*ρ) x)
    (hF : LowerBall f c₀) (hc : 0 < c) (hC : 0 < C)
    (hfr : Frozen.Estimate b ν₀ c₀ 128 c C) (hw : Control f κ a P ε n)
    (hX : 1+‖x‖ ≤ Y) (hz : a^κ * ρ^j ≤ sample (cap (a*ρ)) f x) :
    (a*ρ)^ν₀ * drift b γ f x (a*ρ) (localPairs x L (a*ρ))ᶜ +
      c/Y^3 * K^(-ν₀) * sample (cap (a*ρ)) f x ≤
      (C*(A^5/L+A^(-ν₀))*total P j κ + C*K^(-3-ν₀)*128*(R^j/ρ^j)) *
        sample (cap (a*ρ)) f x := by
  let X := 1+‖x‖
  have hX' : 0 < X := by unfold X; positivity
  have hρ := hp.small.1
  have hr := mul_pos ha.1 hρ
  have hR := hρ.trans_le hp.previous.1
  have hK := zero_lt_one.trans_le hp.band
  have h₁ : 16*X*K ≤ A := (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hX (by norm_num : (0:ℝ) ≤ 16)) hK.le).trans hp.angle
  have h₂ : 16*L*(a*ρ) ≤ 1 := by
    rw [mul_left_comm]
    exact (mul_le_mul_of_nonneg_left hp.unit ha.1.le).trans (by simpa using ha.2)
  have h₃ : a*R ≤ L*(a*ρ) := by
    rw [mul_left_comm L]
    exact mul_le_mul_of_nonneg_left hp.cover ha.1.le
  have ht := hs.potential hf hw hκ hj ha.1 ⟨hR,hp.previous.2⟩ h₃ x
  have h₄ : (∫ v in (closedBall x (L*(a*ρ)))ᶜ, ‖x-v‖^(γ+ν₀)*f v) ≤ total P j κ :=
    (outer_eq he f x _).trans_le ht.le

  have hZ := cap_nonneg hf (a*ρ) x
  have hm := hfr hγ hf (probe_cap hr) hx rfl hZ (show X = _ from rfl) hF
    (fun y _ hy => cap_cover hf hr hy hx y) hp.band h₁ hp.gap h₂ h₄ hi
  have hh := (div_le_div_of_nonneg_left hc.le (pow_pos hX' 3)
    (pow_le_pow_left₀ hX'.le hX 3))
  rw [far_eq hi L]
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ K^(-ν₀))) hZ)).trans (hm.trans ?_)
  rw [add_mul]
  apply add_le_add
  · exact le_of_eq (by ring)
  have hy : 32*X*K*ρ ≤ R := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hX (by norm_num : (0:ℝ) ≤ 32)) hK.le) hρ.le).trans hp.closer
  have hu := returned_mass hf ha.1 hρ hp.previous.1 (hs R ⟨le_rfl,hp.previous.2⟩) hy hz
  exact (mul_le_mul_of_nonneg_left hu (show 0 ≤ C*K^(-3-ν₀) by positivity)).trans_eq (by ring)

end CapMass
end FengWangKac.Boltzmann.Continuation.Viscosity
