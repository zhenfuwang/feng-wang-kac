import FengWangKac.BoltzmannISVPower

/-! # Equivalence of the folded and unfolded classical equations -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace ISV
open JointEntropyPair Sharp Sums InformationTheory LongTime
open Appendix
open scoped ContDiff

variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α r s t d δ ε τ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {H J : ℝ → ℝ} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n}
variable {Z : ∀ n, ℝ → State n}
variable {ξ η z y p₁ p₂ q₁ q₂ : Velocity} {e d₀ e' : Direction} {r' Λ U J₀ B₀ K₀ D₀ : ℝ}
variable {x₀ x₁ x₂ : Event} {m₀ : ℕ} {h : Velocity → ℝ}
variable {P P' : Event → ℝ} {q₀ : Pair} {S₀ : Shell} {F₀ : Frame} {x₃ : Spin}
variable {G₀ G₁ G₂ : Velocity →L[ℝ] ℝ} {ι : Type*} [MeasurableSpace ι] {π₀ : Measure ι}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {φ φ₀ : Velocity → Velocity} {s₀ d₁ d₂ : ℝ} {i₀ : Fin 3}
variable {rates : ℕ → Rate} {χ : Direction → ℝ} {P₀ : Pair → ℝ}

theorem flip_product (f : Velocity → ℝ) (p : Pair) (σ : Direction) :
    mirrorSum (product f f) p (-σ) = mirrorSum (product f f) p σ := by
  have hs (p : Pair) : product f f p.swap = product f f p := mul_comm _ _
  rw [mirrorSum,mirrorSum,mirror_flip,outgoing_flip,outgoing_flip,hs,hs]

theorem flux_average (f : Velocity → ℝ) (b : Angular) (γ : ℝ) (p : Pair) (σ : Direction) :
    Decay.flux (full (unfolded b) γ) f f p σ = (1/2:ℝ) *
      (Decay.flux (full b γ) f f p σ + Decay.flux (full b γ) f f p (-σ)) := by
  unfold Decay.flux
  rw [flip_product]
  by_cases he : speed p = 0
  · simp [full,isotropic,he]
  have hd : cosine p (-σ) = -cosine p σ := dot_flip _ _
  simp only [full_eq he,hd,unfolded,symmetric]
  ring

theorem collision (hf : Decay.Jet 8 2 f L) (hb : b.Folded) (γ : ℝ) :
    Decay.collision (full (unfolded b) γ) f f = Decay.collision (full b γ) f f := by
  have h : Decay.Second (2*4) f _ := hf.second
  funext v
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  exact congrArg ((1/2:ℝ) * ·) (antipodal_average
    (h.flux_int h hb (γ := γ) (fun _ => le_rfl) (v,w)) (flux_average f b γ (v,w))).2

theorem fold (hu : Appendix.Classical (unfolded b) γ u T) (hb : b.Folded) :
    Appendix.Classical b γ u T := by
  refine ⟨hu.trace,hu.positive_time,hu.continuous,hu.decay,fun v t ht => ?_⟩
  obtain ⟨L,hL⟩ := hu.decay t (Ioo_subset_Ioc_self ht)
  rw [← collision (hL t ⟨le_rfl,ht.2.le⟩) hb γ]
  exact hu.equation v t ht

theorem global_fold (hu : GlobalClassical (unfolded b) γ u) (hb : b.Folded) :
    GlobalClassical b γ u :=
  fun T ht => ⟨fold (hu T ht).1 hb,(hu T ht).2⟩

end ISV

end FengWangKac.Boltzmann
