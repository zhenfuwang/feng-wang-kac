import FengWangKac.BoltzmannRightPeakWeak

/-! # One-sided smallness yields the global classical solution and rates -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace RightPeak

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
variable {P₂ : Powers γ ν₀ A}

theorem from_classical (hl : S.Limit φ u) (hf : Datum f C a L)
    (hb : PowerAngles b β ν₀ (π/2) l D)
    (h : ∃ q, GlobalClassical b γ q ∧ Conclusions b γ f C a L q (particles hf.slice hb.folded S.soft) ∧
      ∀ t ≥ 0, u t =ᵐ[volume] q t) :
    RightDecay (-γ-2) u := by
  obtain ⟨q,_,hq,hu⟩ := h
  have ha : 0 < -γ-2 := by linarith only [S.below]
  intro s hs ε hε
  obtain ⟨c,B,r,M,h⟩ := hq.solution (s+1) (by positivity)
  let K := max B 1
  have hK : 0 < K := one_pos.trans_le (le_max_right _ _)
  have hk := Real.rpow_pos_of_pos hK (-γ-2)
  let d := min 1 (ε/K^(-γ-2))
  have hd : 0 < d := lt_min one_pos (div_pos hε hk)
  refine ⟨s+d,lt_add_of_pos_right _ hd,?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  have ht' := hs.trans ht.1.le
  have hi : t ∈ Icc 0 (s+1) := ⟨ht',ht.2.trans (add_le_add le_rfl (min_le_left _ _))⟩
  filter_upwards [hu t ht'] with v hv
  have hv' : u t v ≤ K :=
    hv.trans_le (((h.slice t hi).bounds.upper_const v).trans (le_max_left _ _))
  refine (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
    ((hl.density t ht').nonneg v) hv' ha.le) (sub_nonneg.mpr ht.1.le)).trans ?_
  exact (le_div_iff₀ hk).mp ((show t-s ≤ d by linarith only [ht.2]).trans (min_le_right _ _))

theorem regime (hγ : VerySoft γ) (hν : 0 < ν₀) (hc : γ+ν₀ < -2) :
    Nonempty (Powers γ ν₀ (-γ-2)) :=
  powers hγ hν rfl (by linarith)

/-- No angular restriction beyond the strictly supercritical one is used.
Only one fixed smallness threshold is needed, common to all starting times. -/
theorem small_iff (hl : S.Limit φ u) (hf : Datum f C a L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hg : Fisher.SphereGap (unfolded b) Λ)
    (hd : γ^2 ≤ 4*Λ) (hc : γ+ν₀ < -2) :
    ∃ ε > (0:ℝ), (∀ s > 0, SmallOnRight (-γ-2) u s ε) ↔
      ∃ q, GlobalClassical b γ q ∧ Conclusions b γ f C a L q (particles hf.slice hb.folded S.soft) ∧
      ∀ t ≥ 0, u t =ᵐ[volume] q t := by
  obtain ⟨P₂⟩ := regime S.soft hb.exponent.1 hc
  obtain ⟨ε,hε,he⟩ := improvement P₂ hb f
  refine ⟨ε,hε,?_,fun h s hs => weak_implies
    (((from_classical hl hf hb h).weak hl P₂.pos) s hs.le) hε⟩
  intro hh
  apply CapMass.global_of_trace hl hf hb hg hd rfl (by linarith : 2 ≤ -(γ+ν₀))
  intro t ht n _
  obtain ⟨K,hK⟩ := he hl ht.le (hh t ht)
  exact hK.trace hl ht.le (by linarith) (by linarith only [P₂.gain]) n

end RightPeak
end FengWangKac.Boltzmann.Continuation.Viscosity
