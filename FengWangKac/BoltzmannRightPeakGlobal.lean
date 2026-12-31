import FengWangKac.BoltzmannRightPeakClassical

/-! # One-sided weak integrability characterizes global continuation in the strict supercritical range -/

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

theorem weak_iff (hl : S.Limit φ u) (hf : Datum f C a L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hg : Fisher.SphereGap (unfolded b) Λ)
    (hd : γ^2 ≤ 4*Λ) (hc : γ+ν₀ < -2) :
    WeakPeak (-γ-2) u ↔
    ∃ q, GlobalClassical b γ q ∧ Conclusions b γ f C a L q (particles hf.slice hb.folded S.soft) ∧
      ∀ t ≥ 0, u t =ᵐ[volume] q t := by
  obtain ⟨ε,hε,he⟩ := small_iff hl hf hb hg hd hc
  exact ⟨fun h => he.mp (fun s hs => weak_implies (h s hs.le) hε),
    fun h => (from_classical hl hf hb h).weak hl (by linarith [S.below])⟩

theorem decay_iff (hl : S.Limit φ u) (hf : Datum f C a L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hg : Fisher.SphereGap (unfolded b) Λ)
    (hd : γ^2 ≤ 4*Λ) (hc : γ+ν₀ < -2) :
    RightDecay (-γ-2) u ↔
    ∃ q, GlobalClassical b γ q ∧ Conclusions b γ f C a L q (particles hf.slice hb.folded S.soft) ∧
      ∀ t ≥ 0, u t =ᵐ[volume] q t := by
  exact ⟨fun h => (weak_iff hl hf hb hg hd hc).mp (h.weak hl (by linarith [S.below])),
    from_classical hl hf hb⟩

theorem chaos (hl : S.Limit φ u) (hf : Datum f C a L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hg : Fisher.SphereGap (unfolded b) Λ)
    (hd : γ^2 ≤ 4*Λ) (hc : γ+ν₀ < -2)
    (h : WeakPeak (-γ-2) u) :
    UniformChaos (particles hf.slice hb.folded S.soft) u := by
  obtain ⟨q,_,hq,hq'⟩ := (weak_iff hl hf hb hg hd hc).mp h
  apply (CompactChaos.iff_ae hl hf hb S.soft).mpr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have hp := CompactChaos.point hq.chaos (mem_Ioi.mp ht).le
  have he : (fun n => LongTime.entropyAt (particles hf.slice hb.folded S.soft) u n t) =
      (fun n => LongTime.entropyAt (particles hf.slice hb.folded S.soft) q n t) :=
    funext fun n => tensor_entropy_congr (particles hf.slice hb.folded S.soft n t) (hq' _ (mem_Ioi.mp ht).le)
  unfold CompactChaos.Point
  rw [he]
  exact hp

theorem initial_obstruction (hl : S.Limit φ u) (hf : Datum f C a L) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hc : γ+ν₀ < -2)
    (hg : Fisher.SphereGap (unfolded b) Λ) (hd : γ^2 ≤ 4*Λ) :
    ∃ ε > (0:ℝ), ∀ T, FiniteLife b γ f T → ¬ SmallOnRight (-γ-2) u T ε := by
  obtain ⟨P₂⟩ := regime S.soft hb.exponent.1 hc
  obtain ⟨ε,hε,he⟩ := improvement P₂ hb f
  refine ⟨ε,hε,fun T ht hh => ?_⟩
  obtain ⟨K,hK⟩ := he hl ht.1.le hh
  obtain ⟨n,_,hn⟩ := CapMass.critical_obstruction hl hf hb hg hd rfl
    (by linarith : 2 ≤ -(γ+ν₀)) ht
  exact hn (hK.trace hl ht.1.le (by linarith) (by linarith only [P₂.gain]) n)

end RightPeak
end FengWangKac.Boltzmann.Continuation.Viscosity
