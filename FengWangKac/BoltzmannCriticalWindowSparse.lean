import FengWangKac.BoltzmannCriticalWindowRange

/-! # A test on separated finite ranges of critical density levels -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace CriticalWindow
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

/-- Only a sequence of ranges is required. Both endpoints may diverge arbitrarily fast. -/
def Sparse (u : ℝ → Velocity → ℝ) (T P e c W₀ d A : ℝ) : Prop :=
  ∃ ε > (0:ℝ), ∃ᶠ U : ℝ in atTop, ∀ M ∈ Ico U (U^d), ∀ V ∈ Ico 1 (M^ε),
    test u (T-c/M^e) T P e W₀ A M V

theorem Mean.sparse (h : Mean u T P e c W₀ A) (d : ℝ) :
    Sparse u T P e c W₀ d A := by
  obtain ⟨m,hm⟩ := eventually_atTop.mp h
  exact ⟨1,one_pos,((eventually_ge_atTop m).mono fun U hu M hg V hv =>
    hm M (hu.trans hg.1) V hv.1).frequently⟩

theorem Sparse.route (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hQ : 3 ≤ Q) (hd : 0 < d) (hq : Q-3 < d*(Q-P))
    (hB : 0 < B) (hδ : 0 < δ) (hW : 0 < W₀) (hA : 0 < A) (hc : 0 < c)
    (h : Sparse u T P e c W₀ d A) :
    Route (fun U => B*U^(Q-3)) u T P e c W₀ Q δ A := by
  obtain ⟨η,hη,hr⟩ := large hQ hd hq hB hδ hW
  obtain ⟨ε,hε,hh⟩ := h
  have he := (automatic hl hb hε hA hc P W₀ e).and
    (hr.and (automatic hl hb hη hA hc P W₀ e))
  obtain ⟨m,hm⟩ := eventually_atTop.mp he
  apply (hh.and_eventually ((eventually_ge_atTop m).and (eventually_gt_atTop 0))).mono
  rintro U ⟨hu,hu',hU⟩ M hM
  obtain ⟨h₁,h₂,h₃⟩ := hm M (hu'.trans hM)
  let V := speed δ (B*U^(Q-3)*M^(P-Q)) W₀
  have hp := hU.trans_le hM
  have hv : 1 ≤ V := speed_one hδ (by positivity) hW
  rcases lt_or_ge M (U^d) with hx|hx
  · rcases lt_or_ge V (M^ε) with hy|hy
    · exact hu M ⟨hM,hx⟩ V ⟨hv,hy⟩
    exact h₁ V hy T
  exact h₃ V (h₂ U hU hx) T

theorem sparse_criterion (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hc : γ+ν₀ < -2)
    (hP : 0 < P) (he : P*(3+γ+ν₀) = 3) (hc' : 0 < c)
    (hd : -2-γ < d*(P*ν₀/3)) :
    ∃ A > (0:ℝ), ∀ T > (0:ℝ), Sparse u T P (P*ν₀/3) c (3/ν₀) d A ↔ LocallyBounded u T := by
  have hν := hb.exponent.1
  have hp : 0 < P*ν₀/3 := by positivity
  have hW : 0 < 3/ν₀ := by positivity
  have hd' : 0 < d := lt_of_mul_lt_mul_right
    (by rw [zero_mul]; linarith only [hd,hc,hν]) hp.le
  obtain ⟨Q,hq,hq',hd''⟩ := order S.soft hc hν hP he hd
  have hz : 3 ≤ Q := by linarith only [he,mul_lt_mul_of_pos_left hc hP,hq]
  obtain ⟨B,hB,h₀⟩ := cubic_start hl hz
  obtain ⟨δ,hδ,A,hA,h⟩ := flexible hl hb hc hP he hc' hq hq' _ h₀
  exact ⟨A,hA,fun T ht => ⟨fun hh => h T ht (hh.route hl hb hz hd' hd''
    (one_pos.trans_le hB) hδ hW hA hc'),
    fun hh => (regular_mean hh ht hp hc' hA _ _).sparse d⟩⟩

end CriticalWindow
end FengWangKac.Boltzmann.Continuation.Viscosity
