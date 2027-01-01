import FengWangKac.BoltzmannCriticalMissMoment
import FengWangKac.BoltzmannCriticalMissCut

/-! # Finite temporal moments above the kinetic index and smallness at equality -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace LossWindow
open RightPeak Partial.Smoothing
open Superlevel
open Appendix.Regularized Fisher.LocalCap
open Comparison hiding remainder
open Superlevel (gate)
variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {H Z : ℝ} {ψ χ : Velocity → ℝ} {W : Rate}
variable {y z z' X Y j τ₀ s₀ t₀ : ℝ} {V : Spin} {F G J : Event → ℝ}
variable {B₂ B₃ Bₙ H₀ C₀ L₀ D₀ U₀ K₀ K₁ K₂ m₀ ℓ a₀ a₁ a₂ δ₀ ρ₀ τ₁ μ₀ Λ₀ : ℝ}
variable {k p q : ℕ}
variable {R₀ R₁ C₁ d₀ d₁ z₀ z₁ Y₀ Y₁ P₀ P₁ N₀ N₁ b₀ b₁ t₁ : ℝ}
variable {T₀ T₁ t₂ ρ₁ C₂ κ : ℝ} {H₁ H₂ : ℝ → ℝ}
variable {r₀ R₂ : ℝ} {P₂ : Powers γ ν₀ A}
open Partial
variable {θ p₀ c₀ d₂ L₁ : ℝ} {Z₀ : ℝ → ℝ}
variable {P Q W₀ G₀ F₀ D₁ A₀ V₀ a₀' k₀ k₁ e₀ e₁ R₃ Q₀ m₁ μ τ₂ ζ : ℝ}
open BalanceTail
variable {z₃ E₀ W₁ N₀ G₁ P₃ P₄ : ℝ}
open CriticalTail
open HighTail (index index_mem)
variable {F₁ : ℝ → ℝ} {e W₂ D₂ a₃ X₁ H₃ ζ₀ : ℝ}
variable {J₀ J₁ H₄ H₅ M₀ ε₀ : ℝ}
open HighTail (Weak)
namespace Critical
open LocalMass.Kato.InteriorTrace.CriticalBand.Adaptive
variable {p₁ q₁ w₀ ε₁ ε₂ κ₀ η₀ η₁ z₂ d₃ A₁ B₀ D₃ r₁ r₂ ι₀ θ₀ : ℝ}

def FiniteMoment (u : ℝ → Velocity → ℝ) (T P e α : ℝ) : Prop :=
  ∃ H > (0:ℝ), ∃ B : ℝ, ∀ᶠ M : ℝ in atTop, moment u T P e H α M ≤ B

theorem regular_moment (hl : S.Limit φ u) (ht : 0 < T)
    (h : LocallyBounded u T) (he : 0 < e) (hα : 0 < α) (P H : ℝ) :
    ∀ᶠ M : ℝ in atTop, moment u T P e H α M = 0 := by
  filter_upwards [extinct hl ht h he H] with M hM
  unfold moment
  apply mul_eq_zero_of_right
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro t ht
  rw [hM t ht,zero_div,Real.zero_rpow hα.ne']

theorem finite_iff (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hc : γ+ν₀ < -2) (hp : 3 ≤ P) (he : P*(3+γ+ν₀) = 3)
    (ht : 0 < T) (hα : index γ < α) :
    FiniteMoment u T P (P*ν₀/3) α ↔ LocallyBounded u T := by
  have hα' := (index_mem S.soft).1.trans hα
  have hv := hb.exponent.1
  have hp' : 0 < P := by linarith
  have he' : 0 < P*ν₀/3 := by positivity
  constructor
  · rintro ⟨H,hH,B,h⟩
    by_contra hs
    obtain ⟨c,hc',hh⟩ := heights hl hb hc hp he
    obtain ⟨N,hN⟩ := eventually_atTop.mp (h.and (CriticalWindow.shrinking ht he' H))
    obtain ⟨X,⟨M,hM,hM',h₁⟩,hX,h₂⟩ := ((hh T ht hs H hH N).and
      ((eventually_gt_atTop 0).and ((tendsto_rpow_atTop (sub_pos.mpr hα)).eventually
        (eventually_gt_atTop (B/c))))).exists
    obtain ⟨h₃,h₄⟩ := hN M hM
    have h₅ := duration_moment hl hα' hM' hX (sub_nonneg.mpr h₄.le) h₁
    exact ((div_lt_iff₀' hc').mp h₂).not_ge (h₅.trans h₃)
  intro h
  exact ⟨1,one_pos,0,(regular_moment hl ht h he' hα' P 1).mono fun _ hm => hm.le⟩

theorem borderline (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hc : γ+ν₀ < -2) (hp : 3 ≤ P) (he : P*(3+γ+ν₀) = 3) :
    ∃ c > (0:ℝ), ∀ T > (0:ℝ),
      (∃ H > (0:ℝ), ∀ᶠ M : ℝ in atTop, moment u T P (P*ν₀/3) H (index γ) M < c) ↔
      LocallyBounded u T := by
  have hα := (index_mem S.soft).1
  have hv := hb.exponent.1
  have hp' : 0 < P := by linarith
  have he' : 0 < P*ν₀/3 := by positivity
  obtain ⟨c,hc',hh⟩ := heights hl hb hc hp he
  refine ⟨c,hc',fun T ht => ⟨?_,fun h => ⟨1,one_pos,?_⟩⟩⟩
  · rintro ⟨H,hH,h⟩
    by_contra hs
    obtain ⟨N,hN⟩ := eventually_atTop.mp (h.and (CriticalWindow.shrinking ht he' H))
    obtain ⟨X,⟨M,hM,hM',h₁⟩,hX⟩ :=
      ((hh T ht hs H hH N).and (eventually_gt_atTop 0)).exists
    obtain ⟨h₃,h₄⟩ := hN M hM
    have h₅ := duration_moment hl hα hM' hX (sub_nonneg.mpr h₄.le) h₁
    rw [sub_self,Real.rpow_zero,mul_one] at h₅
    exact h₅.not_gt h₃
  exact (regular_moment hl ht h he' hα P 1).mono fun _ hm => hm.trans_lt hc'

end Critical
end LossWindow
end FengWangKac.Boltzmann.Continuation.Viscosity
