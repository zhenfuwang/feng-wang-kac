import FengWangKac.BoltzmannCriticalMissOccupation

/-! # A duration test at sparse relative heights -/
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

theorem extinct (hl : S.Limit φ u) (ht : 0 < T) (h : LocallyBounded u T) (he : 0 < e)
    (H : ℝ) : ∀ᶠ M : ℝ in atTop, ∀ t ∈ Ioc (T-H/M^e) T, tail M (u t) = 0 := by
  obtain ⟨d,hd,L,hL,hb⟩ := h
  filter_upwards [eventually_ge_atTop L,CriticalWindow.shrinking ht he H,
    CriticalWindow.shrinking hd he H] with M hM h₁ h₂ t h₀
  have ht' : 0 ≤ t := (sub_nonneg.mpr h₁.le).trans h₀.1.le
  have h₃ : t ∈ Metric.ball T d := by
    rw [mem_ball,Real.dist_eq,abs_lt]
    constructor <;> linarith only [h₀.1,h₀.2,h₂,hd]
  apply (Superlevel.tail_zero (hl.density t ht') (hL.trans_le hM)).mpr
  filter_upwards [hb t h₃] with v hv
  exact hv.trans hM

def Sparse (u : ℝ → Velocity → ℝ) (T P e θ c : ℝ) : Prop :=
  ∃ H > (0:ℝ), ∃ N > (0:ℝ), ∃ᶠ X : ℝ in atTop,
    ∀ M ≥ N, X^θ*M^e*occupation u T P e H M X < c

theorem sparse_of_regular (hl : S.Limit φ u) (ht : 0 < T)
    (h : LocallyBounded u T) (he : 0 < e) (hc : 0 < c) (P θ : ℝ) :
    Sparse u T P e θ c := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((eventually_gt_atTop 0).and (extinct hl ht h he 1))
  refine ⟨1,one_pos,N,(hN N le_rfl).1,Eventually.frequently ?_⟩
  filter_upwards [eventually_gt_atTop 0] with X hX M hM
  obtain ⟨h₁,h₂⟩ := hN M hM
  have h₃ : {t ∈ Ioc (T-1/M^e) T | X*M^(1-P) < tail M (u t)} = ∅ := by
    apply eq_empty_of_forall_notMem
    rintro t ⟨ht,hh⟩
    rw [h₂ t ht] at hh
    exact (not_lt.mpr (show 0 ≤ X*M^(1-P) by positivity)) hh
  rw [occupation,h₃,measureReal_empty,mul_zero]
  exact hc

theorem sparse_iff (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hc : γ+ν₀ < -2) (hp : 3 ≤ P) (he : P*(3+γ+ν₀) = 3) :
    ∃ c > (0:ℝ), ∀ T > (0:ℝ),
      Sparse u T P (P*ν₀/3) (index γ) c ↔ LocallyBounded u T := by
  obtain ⟨c,hc',hh⟩ := heights hl hb hc hp he
  have hν := hb.exponent.1
  have hp' : 0 < P := by linarith
  refine ⟨c,hc',fun T ht => ⟨?_,fun h => sparse_of_regular hl ht h (by positivity) hc' P _⟩⟩
  rintro ⟨H,hH,N,_,h⟩
  by_contra hs
  obtain ⟨X,hX,M,hM,_,hx⟩ := (h.and_eventually (hh T ht hs H hH N)).exists
  exact hx.not_gt (hX M hM)

end Critical
end LossWindow
end FengWangKac.Boltzmann.Continuation.Viscosity
