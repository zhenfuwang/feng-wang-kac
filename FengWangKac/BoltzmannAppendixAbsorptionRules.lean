import FengWangKac.BoltzmannAppendixAngularAbsorption

/-! # Addition, scaling and comparison for the grazing absorption inequality -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace Appendix
namespace Regularized
namespace Transport
open Higher HigherBernstein Bernstein Decay
open JointEntropyPair Sharp Sharp.Rosenthal Sums InformationTheory
open scoped ContDiff

variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l c C a A L B K M R T α r s t d δ ε τ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {H J : ℝ → ℝ} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n}
variable {Z : ∀ n, ℝ → State n}
variable {x₀ y₀ z ξ η : Velocity} {h h₀ g₀ f₀ : Velocity → ℝ}
variable {D' U U' V₀ B' σ₀ σ₁ α₀ L₀ L₁ L₂ R₀ t₀ T₀ : ℝ}
variable {k₀ m₀ j₀ : ℕ} {u₀ : ℝ → Velocity → ℝ}
variable {seq : ℕ → Velocity → ℝ} {flows : ℕ → ℝ → Velocity → ℝ} {rates : ℕ → Rate}
variable {stops : ℕ → ℝ} {φ : ℕ → ℕ}
variable {ρ : Measure ℝ} {Λ Λ₀ P₀ : ℝ} {P : Velocity → ℝ} {I : Word} {j₁ j₂ : Fin 3}
variable {V₁ V₂ V₃ X₀ : Velocity} {F₀ F₁ F₂ : Frame} {x₁ x₂ z₀ : Spin} {r₁ r₂ α₁ α₂ N : ℝ}
variable {a₁ a₂ b₁ b₂ : Velocity} {𝒜 𝒝 : Bilinear} {𝒢 ℋ : Covector}
variable {ζ ι D₀ D₁ D₂ G₀ G₁ G₂ A₀ A₁ A₂ : ℝ}
variable {Φ Ψ Φ₁ Φ₂ : RayField} {y y₁ y₂ : RayPoint}
variable {P₁ P₂ P₃ P₄ : Projection} {d₁ d₂ : RayPoint}

namespace Absorption

theorem quadratic (h : ∀ s ∈ Ioc 0 r, H s ≤ B*s^2) (hb : 0 ≤ B) (T : ℝ) :
    Absorption r T B H := by
  refine ⟨fun _ => 0,fun _ => 0,continuousOn_const,continuousOn_const,?_,?_⟩
  · intro s hs
    simpa [arcIntegral] using h s hs
  intro s hs a ha
  simpa using mul_nonneg hb (sq_nonneg a)

theorem mono (h : Absorption r T B H) (hh : ∀ s ∈ Ioc 0 r, J s ≤ H s) :
    Absorption r T B J := by
  obtain ⟨U,D,hu,hd,hp,hq⟩ := h
  exact ⟨U,D,hu,hd,fun s hs => (hh s hs).trans (hp s hs),hq⟩

theorem increase (h : Absorption r T B H) (hh : B ≤ B') :
    Absorption r T B' H := by
  obtain ⟨U,D,hu,hd,hp,hq⟩ := h
  exact ⟨U,D,hu,hd,fun s hs => (hp s hs).trans (sub_le_sub (add_le_add (mul_le_mul_of_nonneg_right hh (sq_nonneg s)) le_rfl) le_rfl),
    fun s hs a ha => (hq s hs a ha).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hh (sq_nonneg _)))⟩

theorem add (h : Absorption r T B H) (h' : Absorption r T B' J) :
    Absorption r T (B+B') (fun s => H s + J s) := by
  obtain ⟨U,D,hu,hd,hp,hq⟩ := h
  obtain ⟨V,D',hv,hd',hp',hq'⟩ := h'
  refine ⟨fun s => U s + V s,fun s => D s + D' s,hu.add hv,hd.add hd',?_,?_⟩
  · intro s hs
    have hm : Ioc (0:ℝ) s ⊆ Icc 0 r := Ioc_subset_Icc_self.trans (Icc_subset_Icc_right hs.2)
    have hi := (hu.integrableOn_compact (μ := volume) isCompact_Icc).mono_set hm
    have hj := (hv.integrableOn_compact (μ := volume) isCompact_Icc).mono_set hm
    refine (add_le_add (hp s hs) (hp' s hs)).trans_eq ?_
    unfold arcIntegral
    rw [integral_add hi hj]
    ring
  intro s hs a ha
  rw [mul_add]
  exact (add_le_add (hq _ hs _ ha) (hq' _ hs _ ha)).trans_eq (by ring)

theorem scale (h : Absorption r T B H) (hc : 0 ≤ c) :
    Absorption r T (c*B) (fun s => c*H s) := by
  obtain ⟨U,D,hu,hd,hp,hq⟩ := h
  refine ⟨fun s => c*U s,fun s => c*D s,continuousOn_const.mul hu,continuousOn_const.mul hd,?_,?_⟩
  · intro s hs
    refine (mul_le_mul_of_nonneg_left (hp s hs) hc).trans_eq ?_
    unfold arcIntegral
    rw [integral_const_mul]
    ring
  intro s hs a ha
  rw [mul_left_comm]
  exact (mul_le_mul_of_nonneg_left (hq s hs a ha) hc).trans_eq (by ring)

end Absorption

end Transport
end Regularized
end Appendix

end FengWangKac.Boltzmann
