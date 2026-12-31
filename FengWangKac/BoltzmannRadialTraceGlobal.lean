import FengWangKac.BoltzmannRadialTracePersistence

/-! # A finite one-sided weak norm suffices even at equality in the spherical gap -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace RadialTrace
open Fisher RightPeak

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
variable {p₁' p₂' α₂ θ₂' θ₃ z'₀ z'₁ z'₂ J₀' a₂ a₃ u₁ u₂ F₀ F₂ F₃ G₀ G₂ G₃ h₂ h₃ : ℝ}
variable {U₀' : Frame} {S₀ : Shell} {x₁ : Event} {n₂ : ℕ}

theorem finite_gain (hl : S.Limit φ u) (P₂ : Powers γ ν₀ A)
    (hb : PowerAngles b β ν₀ (π/2) l D)
    (hs : 0 ≤ s) (h : FiniteOnRight A u s) :
    ∃ L, CapMass.Growth (u s) 0 L (2+P₂.p) := by
  obtain ⟨ε,_,T,hT,Z₁,hh⟩ := h
  obtain ⟨T₀,ht,ht'⟩ := exists_between hT
  have hv := version_limit hl
  have hf : ∀ y ≥ 0, PositiveDensity (version S φ y) := fun _ hy => version_density hl hy
  have hm := hh.version_of hl hs
  have h₀ := RadialTrace.vanishing hv hf hb P₂ hm hs hT ht'
  obtain ⟨L,hL⟩ := RightPeak.maximum hv hf P₂ hb (hm.shorter ht'.le) hs ht h₀
  exact ⟨L,RightPeak.congr hL (version_eq hl hs)⟩

theorem finite_obstruction (hl : S.Limit φ u) (hf : Datum f C a L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hg : Fisher.SphereGap (unfolded b) Λ)
    (hd : γ^2 ≤ 4*Λ) (hc : γ+ν₀ < -2)
    (ht : FiniteLife b γ f T) : ¬ FiniteOnRight (-γ-2) u T := by
  obtain ⟨P₂⟩ := regime S.soft hb.exponent.1 hc
  intro h
  obtain ⟨K,hK⟩ := RadialTrace.finite_gain hl P₂ hb ht.1.le h
  obtain ⟨n,_,hn⟩ := CapMass.critical_obstruction hl hf hb hg hd rfl
    (by linarith : 2 ≤ -(γ+ν₀)) ht
  exact hn (hK.trace hl ht.1.le (by linarith) (by linarith only [P₂.gain]) n)

/-- No common bound on the weak norms or on the lengths of the
right intervals is required. -/
theorem finite_iff (hl : S.Limit φ u) (hf : Datum f C a L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hg : Fisher.SphereGap (unfolded b) Λ)
    (hd : γ^2 ≤ 4*Λ) (hc : γ+ν₀ < -2) :
    (∀ s > 0, FiniteOnRight (-γ-2) u s) ↔
    ∃ q, GlobalClassical b γ q ∧ Conclusions b γ f C a L q (particles hf.slice hb.folded S.soft) ∧
      ∀ t ≥ 0, u t =ᵐ[volume] q t := by
  obtain ⟨P₂⟩ := regime S.soft hb.exponent.1 hc
  refine ⟨fun h => ?_,fun h s hs => ⟨1,one_pos,weak_implies
    (((from_classical hl hf hb h).weak hl P₂.pos) s hs.le) one_pos⟩⟩
  apply CapMass.global_of_trace hl hf hb hg hd rfl (by linarith : 2 ≤ -(γ+ν₀))
  intro t ht n _
  obtain ⟨K,hK⟩ := RadialTrace.finite_gain hl P₂ hb ht.le (h t ht)
  exact hK.trace hl ht.le (by linarith) (by linarith only [P₂.gain]) n

theorem finite_chaos (hl : S.Limit φ u) (hf : Datum f C a L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hg : Fisher.SphereGap (unfolded b) Λ)
    (hd : γ^2 ≤ 4*Λ) (hc : γ+ν₀ < -2)
    (h : ∀ s > 0, FiniteOnRight (-γ-2) u s) :
    UniformChaos (particles hf.slice hb.folded S.soft) u :=
  chaos hl hf hb hg hd hc ((weak_iff hl hf hb hg hd hc).mpr
    ((RadialTrace.finite_iff hl hf hb hg hd hc).mp h))

theorem finite_at (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hc : γ+ν₀ < -2) (he : -2 < γ+2*ν₀) (ht : 0 < T) :
    FiniteOnRight (-γ-2) u T ↔ T ∈ smoothTimes u := by
  obtain ⟨P₂⟩ := regime S.soft hb.exponent.1 hc
  obtain ⟨n,hn⟩ := SliceBound.admissible S hb hc
  refine ⟨fun h => ?_,fun h => ⟨1,one_pos,
    weak_implies ((weak_at hl hb hc he ht).mpr h) one_pos⟩⟩
  obtain ⟨K,hK⟩ := RadialTrace.finite_gain hl P₂ hb ht.le h
  rw [SliceBound.regular_iff hl hb hc he ht,SliceBound.height_power hl hb rfl
    (by linarith : 2 ≤ -(γ+ν₀)) hn ht (SliceBound.nonpersistent S φ hb hc he T)]
  exact ⟨_,by linarith only [P₂.gain],K,hK⟩

end RadialTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
