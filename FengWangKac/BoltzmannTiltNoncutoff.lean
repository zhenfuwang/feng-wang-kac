import FengWangKac.BoltzmannTiltCutControl
import FengWangKac.BoltzmannEntropyRemoval

/-! # The short-time matching estimate against the mixture after cutoff removal -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped Topology ENNReal

namespace FengWangKac.Boltzmann

namespace Matching

variable {n : ℕ} {i j k l : Fin n}
variable {I J : Finset (Fin n)} {M M' : Finset (Fin n × Fin n)} {e e' : Fin n × Fin n}
variable {w v : Fin n × Fin n → ℝ} {p q r s t a b c C R D K L B : ℝ}
open Finset
variable {N m h₀ : ℕ} {u f g : Velocity → ℝ} {T H P Q : Pair → ℝ}
variable {X Y : Configuration n} {x y z : Velocity} {μ : Measure Velocity}
variable {M₀ d δ a₀ A τ ε B₀ : ℝ}
open Sums Sharp.Rosenthal
variable {M d₀ B₁ θ : ℝ} {F G : Configuration n → ℝ}

namespace Tilt
open Uniformization
variable {W W' W₀ : Rate} {γ ν₀ L₀ L₁ L₂ R₀ C₀ A₀ T₀ : ℝ} {β : ℝ → ℝ}
variable {V : Configuration n} {S : Set (Configuration n)}
variable {p₀ : Pair} {σ ω : Direction} {x₀ : State n}
variable {p₁ p₂ : Pair} {v₀ v₁ v₂ w₀ w₁ w₂ : Velocity} {b₀ : Angular}
variable {a₁ a₂ a₃ b₁ b₂ b₃ c₁ c₂ c₃ d₁ d₂ d₃ : ℝ}
open scoped InnerProductSpace NNReal
variable {φ ψ : ℝ → Configuration n → ℝ} {z₀ : State n} {Φ Ψ : Configuration n → ℝ}

theorem CutControl.law (h : CutControl b₀ γ f Q L R B ε K) : Law f Q := by
  obtain ⟨_,_,_,_,_,ha,_,_⟩ := Eventually.exists h
  exact ha.toLaw

theorem CutControl.mixture_bound (h : CutControl b₀ γ f Q L R B ε K)
    (hn : 2 ≤ n) (hγ : VerySoft γ) (hb₀ : b₀.Folded)
    (hf : LogSlice f c C₀ a A L₀) (hg : ∀ v, partner f Q v * f v ≤ bell C₀ a v)
    (hP : 0 ≤ B₀) (hj : CenteredPrice b₀ γ c C₀ a L₀ (tailLevel C₀ a) B₀)
    (hc : 0 ≤ C) (hm : SmallMotion Q C) (hq : Controlled Q R L₁ B₁)
    (hw : Window n L t) (ht : t ≤ 1) (hb : 8*(speed n L*t)*B₁ ≤ 1)
    (hl : Dimer.level n ≤ R^2) (hp : 0 < s) (hB : 0 ≤ B)
    (hh : 4*(n:ℝ)⁻¹ + startPrice b₀ L₀ C₀ a * t ≤ d₀) (hτ : speed n L*t ≤ d₀)
    (hd : 1 ≤ n*d) (hd' : d₀ ≤ d) (he : ε ≤ d) (hr : tailBudget R C₀ a ≤ d₀) :
    let Y := hf.datum.solution hn hb₀ hγ.nonpos t
    let G := tensorDensity (N := n) (mixture f Q (speed n L*t))
    EntropyPair Y G ∧ normalizedEntropy Y G ≤
      sectorPrice n b₀ B₀ L₀ C₀ a R L B K d s C d₀ t L₁ +
        Boltzmann.tailError (c/2) C₀ a A * (n:ℝ)⁻¹ := by
  have hv := Set.right_mem_Icc.mpr hw.time
  have hg' := h.law.mixture_density (hw.lt hv)
  have hf' := h.law.upper_mixture hf.bounds (hw.mem hv) hg
  refine hf.datum.entropy_limit hn hb₀ hγ.nonpos hw.time
    (Q := fun _ => mixture f Q (speed n L*t)) hg' (fun _ => tendsto_const_nhds)
    ?_ tendsto_const_nhds
  filter_upwards [h,eventually_good_cut hb₀] with ρ hhρ hρ
  obtain ⟨W,W',D,hz,ha,hu,hs⟩ := hhρ
  have hf₀ := hρ.part hγ
  obtain ⟨hi,hh'⟩ := ha.sector_bound hz hn hf₀.bounded hf₀.dominated hu hs hγ hf hP hj
    hc hm hq hw ht hb hl hp hB hh hτ hd hd' he hr
  dsimp only [GaussianDatum.truncated]
  rw [regularized_eq hn hb₀ hγ.nonpos hρ.range.1 hρ.range.2]
  exact bounded_mixture hf.datum hn hf₀.bounded hw.time hg' hf' hi hh'

end Tilt

end Matching

end FengWangKac.Boltzmann
