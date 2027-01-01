import FengWangKac.BoltzmannPeakAbsoluteDisjoint

/-! # Uniform Lipschitz control on compact intervals by local estimates -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Partial
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix Relaxation

variable {c C a A L B K K' M R U T r s d δ ε τ γ l D ν₀ κ η ρ θ α : ℝ}
variable {f g : Velocity → ℝ} {v w z : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {x y : ℝ} {n j : ℕ}
variable {b' b₁ b₂ : Angular} {γ₀ γ₁ γ₂ k k' m h X Y P Q N G Z V σ d₀ p q τ₀ η₀ : ℝ}
namespace SharpPeak.Physical.Variation
open Fisher.LocalCap Nested.Endpoint.Polynomial
open Viscosity
variable {I J W E U₀ H₀ D₀ R₀ t t₀ t₁ α₀ p₀ q₀ γ₃ Λ : ℝ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f} {i m₀ : ℕ}
open Peaks Smoothing
open Appendix.Regularized hiding height
variable {F B₀ : ℝ → ℝ}
open Appendix.ClassicalUpgrade Appendix.ClassicalUpgrade.HigherOrder
open Appendix.ClassicalUpgrade.HigherOrder.Spacetime
variable {Z₀ Z₁ : ℝ → ℝ} {E₀ : Set ℝ} {a₀ a₁ a₂ d₁ V₀ A₀ : ℝ}
variable {ξ : Velocity} {m₁ : ℕ}
variable {E₁ : Set ℝ} {E₂ : ℕ → Set ℝ}
open scoped Interval NNReal
variable {I₀ : ℕ → ℝ × ℝ} {J₀ : Finset ℕ} {F₀ : ℝ → ℝ}
variable {X₀ : Set (ℝ × ℝ)} {x₀ y₀ : ℝ}

def Scaled (F : ℝ → ℝ) (X₀ : Set (ℝ × ℝ)) :=
  ∃ M ≥ (0:ℝ), ∀ q ∈ X₀, dist (F q.1) (F q.2) ≤ M*dist q.1 q.2

theorem Scaled.union {X₁ : Set (ℝ × ℝ)} (h : Scaled F X₀) (h' : Scaled F X₁) :
    Scaled F (X₀ ∪ X₁) := by
  obtain ⟨M,hM,hm⟩ := h
  obtain ⟨K,hK,hk⟩ := h'
  refine ⟨M+K,add_nonneg hM hK,fun q hq => ?_⟩
  rcases hq with hq|hq
  · exact (hm q hq).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hK) dist_nonneg)
  exact (hk q hq).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hM) dist_nonneg)

theorem compact_bound (he : IsCompact E₀) (hc : ∀ t ∈ E₀, ContinuousAt F t)
    (h : ∀ t ∈ E₀, ∃ K : ℝ≥0, ∃ U ∈ 𝓝 t, LipschitzOnWith K F U) :
    ∃ K : ℝ≥0, LipschitzOnWith K F E₀ := by
  suffices Scaled F (E₀ ×ˢ E₀) by
    obtain ⟨M,hM,hm⟩ := this
    exact ⟨⟨M,hM⟩,LipschitzOnWith.of_dist_le_mul fun x hx y hy => hm (x,y) ⟨hx,hy⟩⟩
  refine (he.prod he).induction_on (p := Scaled F) ⟨0,le_rfl,by simp⟩
    (fun _ _ he h => ?_) (fun _ _ => Scaled.union) ?_
  · obtain ⟨M,hM,hm⟩ := h
    exact ⟨M,hM,fun _ hx => hm _ (he hx)⟩
  rintro ⟨x,y⟩ ⟨hx,hy⟩
  by_cases hh : x = y
  · subst y
    obtain ⟨K,U,hU,hl⟩ := h x hx
    exact ⟨U ×ˢ U,mem_nhdsWithin_of_mem_nhds (prod_mem_nhds hU hU),K,K.coe_nonneg,
      fun _ hz => hl.dist_le_mul _ hz.1 _ hz.2⟩
  have hd := dist_pos.mpr hh
  let K := (1+dist (F x) (F y))/dist x y
  have hh' : dist (F x) (F y) < K*dist x y := by
    rw [show K*dist x y = _ from div_mul_cancel₀ (1+dist (F x) (F y)) hd.ne']
    linarith
  let U := {q : ℝ × ℝ | dist (F q.1) (F q.2) < K*dist q.1 q.2}
  have hu : U ∈ 𝓝 (x,y) := by
    have h₁ := (hc x hx).comp (continuous_fst.continuousAt (x := (x,y)))
    have h₂ := (hc y hy).comp (continuous_snd.continuousAt (x := (x,y)))
    exact (h₁.dist h₂).eventually_lt
      (continuousAt_const.mul (continuousAt_fst.dist continuousAt_snd)) hh'
  exact ⟨U,mem_nhdsWithin_of_mem_nhds hu,K,by unfold K; positivity,fun _ h => le_of_lt h⟩

end SharpPeak.Physical.Variation
end FengWangKac.Boltzmann.Continuation.Partial
