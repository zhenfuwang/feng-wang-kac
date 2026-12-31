import FengWangKac.BoltzmannCapMassExponents

/-! # Geometric separation at all sufficiently small relative radii -/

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

variable {π₁ : Powers κ ν₀ j}

structure Placement (ρ R K A L Y : ℝ) : Prop where
  small : ρ ∈ Ioc (0:ℝ) 1
  previous : R ∈ Icc ρ 1
  center : 1 ≤ Y
  band : 1 ≤ K
  angle : 16*Y*K ≤ A
  gap : 16*A ≤ L
  unit : 16*L*ρ ≤ 1
  closer : 32*Y*K*ρ ≤ R
  cover : R ≤ L*ρ

theorem Powers.placement (π₁ : Powers κ ν₀ j) :
    ∀ᶠ ρ in 𝓝[>] (0:ℝ), Placement ρ (ρ^π₁.q) (ρ^(-π₁.k))
      (ρ^(-π₁.w)) (ρ^(-π₁.ℓ)) (ρ^(-π₁.η)) := by
  have h₁ := (((Power.const 16).mul (Power.base (-π₁.η))).mul
    (Power.base (-π₁.k))).small (δ := -π₁.w) (by linarith [π₁.angle])
  have h₂ := ((Power.const 16).mul (Power.base (-π₁.w))).small (δ := -π₁.ℓ)
    (by linarith [π₁.distant])
  have h₃ := (((Power.const 16).mul (Power.base (-π₁.ℓ))).mul Power.linear).small
    (δ := 0) (by linarith [π₁.small])
  have h₄ := ((((Power.const 32).mul (Power.base (-π₁.η))).mul
    (Power.base (-π₁.k))).mul Power.linear).small (δ := π₁.q) (by linarith [π₁.shift])
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (ge_mem_nhds zero_lt_one),
    h₁.unit,h₂.unit,h₃.unit,h₄.unit] with ρ hρ hρ' ha hl hr hs
  have hp := mem_Ioi.mp hρ
  change ρ ≤ 1 at hρ'
  rw [Real.rpow_zero] at hr
  refine ⟨⟨hp,hρ'⟩,⟨?_,Real.rpow_le_one hp.le hρ' π₁.radius.1.le⟩,?_,?_,ha,hl,hr,hs,?_⟩
  · exact (Real.rpow_one ρ).symm.trans_le
      (Real.rpow_le_rpow_of_exponent_ge hp hρ' π₁.radius.2.le)
  · exact (Real.rpow_zero ρ).symm.trans_le
      (Real.rpow_le_rpow_of_exponent_ge hp hρ' (by linarith [π₁.position]))
  · exact (Real.rpow_zero ρ).symm.trans_le
      (Real.rpow_le_rpow_of_exponent_ge hp hρ' (by linarith [π₁.narrow]))
  · rw [← Real.rpow_add_one hp.ne']
    exact Real.rpow_le_rpow_of_exponent_ge hp hρ' (by linarith [π₁.reaches])

theorem Placement.angle_large (h : Placement ρ R K A L Y) : 1 ≤ A :=
  (one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by norm_num : (1:ℝ) ≤ 16) h.center) h.band).trans h.angle

theorem Placement.local_large (h : Placement ρ R K A L Y) : 4 ≤ L :=
  by linarith only [h.angle_large,h.gap]

end CapMass
end FengWangKac.Boltzmann.Continuation.Viscosity
