import FengWangKac.BoltzmannHighTailGlobal

/-! # Recovering critical ball growth from an excess distribution on a single slice -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace BalanceTail
open RightPeak Partial.Smoothing
open Superlevel
open Appendix.Regularized Fisher.LocalCap Comparison
open Superlevel (gate)
variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {H Z : ℝ} {ψ χ : Velocity → ℝ} {W : Rate}
variable {y z z' X Y h j τ₀ s₀ t₀ : ℝ} {V : Spin} {F G J : Event → ℝ}
variable {B₂ B₃ Bₙ H₀ C₀ L₀ D₀ U₀ K₀ K₁ K₂ m₀ ℓ a₀ a₁ a₂ δ₀ ρ₀ τ₁ μ₀ Λ₀ : ℝ}
variable {k p q : ℕ}
variable {R₀ R₁ C₁ d₀ d₁ z₀ z₁ Y₀ Y₁ P₀ P₁ N₀ N₁ b₀ b₁ t₁ : ℝ}
variable {T₀ T₁ t₂ ρ₁ C₂ κ : ℝ} {H₁ H₂ : ℝ → ℝ}
variable {r₀ R₂ : ℝ} {P₂ : Powers γ ν₀ A}
open Partial
variable {θ p₀ c₀ d₂ L₁ : ℝ} {Z₀ : ℝ → ℝ}
variable {P Q W₀ G₀ F₀ D₁ A₀ V₀ a₀' k₀ k₁ e₀ e₁ R₃ Q₀ m₁ μ τ₂ ζ : ℝ}

/-- Integrated superlevel decay with the weak Lᵖ exponent. -/
def Decay (f : Velocity → ℝ) (P X : ℝ) : Prop :=
  ∀ M > (0:ℝ), tail M f ≤ X*M^(1-P)

theorem ball (hf : Density f) (hM : 0 < M) (hr : 0 < r) (x : Velocity) :
    (∫ v in closedBall x r, f v) ≤ π*4/3*r^3*M + tail M f := by
  have hu : IntegrableOn (fun _ => M) (closedBall x r) :=
    integrableOn_const measure_closedBall_lt_top.ne
  have he := excess_int hf hM.le
  have hv := integral_mono (hf.integrable.integrableOn (s := closedBall x r))
    (hu.add he.integrableOn) (fun v => show f v ≤ M + max (f v-M) 0 by
      linarith only [le_max_left (f v-M) 0])
  simp only [Pi.add_apply] at hv
  rw [integral_add hu he.integrableOn,setIntegral_const,smul_eq_mul,
    volume_velocity_ball x hr.le] at hv
  exact hv.trans (add_le_add_left (setIntegral_le_integral he
    (ae_of_all _ (excess_nn M f))) _)

theorem Decay.growth (h : Decay f P X) (hf : Density f) (hP : 0 < P) :
    CapMass.Growth f 0 (π*4/3+X) (3-3/P) := by
  intro r hr _ _
  let M := r^(-3/P)
  have hM : 0 < M := by unfold M; positivity
  have he : M^(1-P) = r^(3-3/P) := by
    unfold M
    rw [← Real.rpow_mul hr.le,show -3/P*(1-P) = 3-3/P by field_simp; ring]
  have hu : r^3*M = r^(3-3/P) := by
    unfold M
    rw [← Real.rpow_natCast,← Real.rpow_add hr]
    push_cast
    rw [neg_div,← sub_eq_add_neg]
  refine CapMass.peak_le fun x => (CapMass.sample_ball hf hr x).trans
    ((ball hf hM hr x).trans ((add_le_add_left (h M hM) _).trans_eq ?_))
  rw [mul_assoc _ (r^3),he,hu,add_mul]

theorem Decay.regular (h : Decay (u t) P X) (hl : S.Limit φ u)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hc : γ+ν₀ < -2) (ht : 0 < t)
    (hP : 0 < P) (hp : 3 < P*(3+γ+ν₀)) : LocallyBounded u t := by
  have he := (div_lt_iff₀' hP).mpr hp
  exact Superlevel.regular_of_power hl hb rfl (by linarith : 2 ≤ -(γ+ν₀)) ht
    (by linarith only [he] : -(γ+ν₀) < 3-3/P) (h.growth (hl.density _ ht.le) hP)

end BalanceTail
end FengWangKac.Boltzmann.Continuation.Viscosity
