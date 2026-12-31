import FengWangKac.BoltzmannMassTimeDrift

/-! # A guaranteed interval of concentration at a new scale -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace MassTime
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

theorem angular_lt (P₂ : RightPeak.Powers γ ν₀ A) : ν₀ < 1 := by
  have hp := mul_pos P₂.ppos (P₂.pos.trans P₂.high)
  linarith only [index_gt P₂,P₂.sub,hp]

def delay (f : Velocity → ℝ) (G : ℝ) (P₂ : RightPeak.Powers γ ν₀ A) :=
  1/(1+16*lossCost f G P₂)

theorem delay_mem (hn : 0 ≤ lossCost f G P₂) : delay f G P₂ ∈ Ioc (0:ℝ) 1 :=
  ⟨by unfold delay; positivity,(div_le_one (by positivity : 0 < 1+16*lossCost f G P₂)).mpr
    (by linarith only [hn])⟩

theorem spent (hc : 0 ≤ C) (hX : 0 < X) (hR : 0 < R)
    (ht : t-τ ≤ 1/(1+16*C)*R^A / X^q) :
    8*C*X^q*(X*R^2)/R^A * (t-τ) ≤ X*R^2/2 := by
  refine (mul_le_mul_of_nonneg_left ht (by positivity)).trans ?_
  have hp : 0 < 1+16*C := by positivity
  field_simp
  nlinarith only [mul_pos hX (sq_pos_of_pos hR)]

theorem hold (hl : S.Limit φ u) (hf : ∀ y ≥ 0, PositiveDensity (u y))
    (hb : PowerAngles b β ν₀ (π/2) l D) (P₂ : RightPeak.Powers γ ν₀ A)
    (hG : Charges b ν₀ G) (hr : 0 < r) (hK : 1 ≤ K)
    (hs : r ≤ R) (hu : R ≤ 1) (hx : K*R^P₂.p ≤ 1)
    (hτ : 0 ≤ τ) (ht : τ ≤ t)
    (hwait : t-τ ≤ delay f G P₂ * R^A / (K*R^P₂.p)^P₂.q)
    (hg : ∀ y ∈ Icc τ t, Growth (u y) (2*r) K (2+P₂.p))
    (hm : K*R^P₂.p*R^2 ≤ CapMass.peak (u τ) R) :
    K*R^P₂.p*R^2 / 2 ≤ CapMass.peak (u t) R := by
  have hR := hr.trans_le hs
  have hk := one_pos.trans_le hK
  have h₁ : Icc τ t ⊆ Ici 0 := fun _ hy => hτ.trans hy.1
  have h₂ : Ioc τ t ⊆ Ioi 0 := fun _ hy => hτ.trans_lt hy.1
  have ha := spent (cost_nn P₂ hb.exponent.1 S.soft (zero_le_one.trans hG.size) f)
    (by positivity : 0 < K*R^P₂.p) hR hwait
  suffices hh : CapMass.peak (u τ) R ≤ CapMass.peak (u t) R +
      8*lossCost f G P₂*(K*R^P₂.p)^P₂.q*(K*R^P₂.p*R^2)/R^A * (t-τ) by
    linarith only [ha,hm,hh]
  refine backward_step ht ((path_lip hl hR hu).mono h₁) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc,
    ae_mono (Measure.restrict_mono h₂ le_rfl) (path_ae hl hb (angular_lt P₂) hR hu)]
    with y hy hh
  obtain ⟨x,hx₀,hx₁⟩ := hh
  have hy' := hτ.trans hy.1.le
  rw [hx₁]
  exact motion_estimate hl hy' (hf _ hy') hb P₂ hG hr hK (hg y ⟨hy.1.le,hy.2⟩) hs hx hx₀

end MassTime
end FengWangKac.Boltzmann.Continuation.Viscosity
