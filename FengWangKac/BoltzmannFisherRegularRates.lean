import FengWangKac.BoltzmannFisherRegular
import FengWangKac.BoltzmannRelaxationUniform
import FengWangKac.BoltzmannRelaxationFull
import FengWangKac.BoltzmannVerySoftTheorem

/-! # Local Fisher estimates and uniform entropic chaos for global logarithmic solutions -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace Fisher
open JointEntropyPair Sharp Sums InformationTheory LongTime
open Appendix Appendix.Regularized Appendix.Regularized.Transport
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

theorem regular_global (hu : Regular b γ u)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hγ : VerySoft γ)
    (hg : SphereGap (unfolded b) Λ) (hd : γ^2 ≤ 4*Λ) :
    AntitoneOn (fun t => information (u t)) (Ici 0) := by
  intro s hs t ht hst
  obtain ⟨_,_,_,_,_,hq⟩ := hu t ht
  exact regular_antitone hq hb hγ hg hd ⟨hs,hst⟩ (right_mem_Icc.mpr ht) hst

theorem regular_uniform (hu : Regular b γ u) (hf : LogSlice (u 0) c C a A L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hγ : VerySoft γ)
    (hg : SphereGap (unfolded b) Λ) (hd : γ^2 ≤ 4*Λ) :
    let Z := particles hf hb.folded hγ
    let g := equilibriumDensity (u 0)
    GlobalRates b γ u C a Z ∧ Relaxes u g ∧
      Tendsto (fun t => weightedDistance (u t) g) atTop (𝓝 0) ∧
      WeightedAverage u g ∧ UniformFloor u ∧ UniformChaos Z u := by
  have hi : FisherBound u (∫ v, energyDensity (amplitude (u 0)) v) := by
    intro t ht
    have hp := zero_le_one.trans ht
    obtain ⟨_,_,_,_,_,hs⟩ := hu.slice hp
    have he := regular_global hu hb hγ hg hd (mem_Ici.mpr le_rfl) (mem_Ici.mpr hp) hp
    exact ⟨amplitude_energy_int hs,le_of_mul_le_mul_left he (by norm_num : (0:ℝ) < 4)⟩
  obtain ⟨h,hr,hl,hc⟩ := Relaxation.uniform hu hf hb hγ hi
  obtain ⟨he,ha⟩ := Relaxation.weighted hu hb hγ hi
  exact ⟨h,hr,he,ha,hl,hc⟩

theorem local_rates (hf : Datum f C a L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hγ : VerySoft γ)
    (hg : SphereGap (unfolded b) Λ) (hd : γ^2 ≤ 4*Λ) (hT : 0 < T) :
    ∃ τ ∈ Ioc 0 T, ∃ u c K s M, u 0 = f ∧ LogSolution b γ u τ c K s (L+1) M ∧
      (∀ t ∈ Icc 0 τ, SameMoments (u t) f) ∧
      (∀ q : ℝ → Velocity → ℝ, q 0 = f → Interior b γ q τ → EqOn q u (Icc 0 τ)) ∧
      AntitoneOn (fun t => information (u t)) (Icc 0 τ) ∧
      (∀ t ∈ Icc 0 τ, Expected volume (fun v => u t v^3) (cubicCap f)) ∧
      VerySoftRates b γ u τ K s (L+1) := by
  obtain ⟨τ,ht,u,c,K,s,M,hi,hu,hm,he,h⟩ := very_soft_potentials hf hb hγ hT
  subst f
  exact ⟨τ,ht,u,c,K,s,M,rfl,hu,hm,he,regular_antitone hu hb hγ hg hd,
    fun _ => regular_cubic hu hb hγ hg hd,h⟩

end Fisher

end FengWangKac.Boltzmann
