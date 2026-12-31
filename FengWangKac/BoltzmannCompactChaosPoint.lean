import FengWangKac.BoltzmannCompactChaosTilt

/-! # Convergence at a fixed time and changes of reference for a viscosity solution -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff
namespace FengWangKac.Boltzmann
namespace Continuation.CompactChaos
open JointEntropyPair Sharp Sums InformationTheory LongTime

variable {n : ℕ} {i j k : Fin n} {W : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α m r s t d δ ε τ Λ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n} {Z : ∀ n, ℝ → State n}
variable {seq : ℕ → Velocity → ℝ} {ι : Type*} {φ : ℕ → ℕ} {h : Velocity → ℝ}
open Viscosity Partial Partial.Smoothing
variable {P : Scheme b γ f} {times : ℕ → ℝ}
open Terminal Appendix

def Point (Z : ∀ n, ℝ → State n) (u : ℝ → Velocity → ℝ) (s : ℝ) : Prop :=
  Tendsto (fun n => entropyAt Z u n s) atTop (𝓝 0)

theorem finite (hP : P.Limit φ u) (hf : Datum f C a L) (hb : b.Folded)
    (hγ : VerySoft γ) (hn : 2 ≤ n) (ht : 0 ≤ t) :
    EntropyPair (particles hf.slice hb hγ n t) (tensorDensity (version P φ t)) := by
  obtain ⟨d,hd,A,hA,hl⟩ := version_floor P φ ht
  have hl' : Floor (version P φ t) d A := ⟨hd,hA,hl t (right_mem_Icc.mpr ht)⟩
  obtain ⟨_,_,_,_,hg⟩ := thermal_stationary zero_lt_one (0:Velocity)
  exact (compare (by omega : 0 < n) hg.density (version_density hP ht)
    (upper_datum hg.density hg.bounds) hl' (hg.finite hf.slice hb hγ hn ht)).1

theorem frozen (hP : P.Limit φ u) (hf : Datum f C a L) (hb : b.Folded)
    (hγ : VerySoft γ) (hs : 0 ≤ s)
    (hp : Point (particles hf.slice hb hγ) (version P φ) s)
    (hg : PositiveDensity g) (hu : TwoGaussians g d M l D) :
    Tendsto (fun n => stationaryAt (particles hf.slice hb hγ) g n s) atTop
      (𝓝 (velocityEntropy (version P φ s) g)) := by
  let Z := particles hf.slice hb hγ
  let w := version P φ
  have hh : Tendsto (fun n => entropyAt Z w n s) atTop (𝓝 0) := hp
  have hv := version_limit hP
  obtain ⟨α,hα,_,_,h₁⟩ := exponential hv hf hs
  obtain ⟨B,_,hk⟩ := from_moment (version_density hP hs) hg (floor_of_bounds hu)
    hα (h₁ s (right_mem_Icc.mpr hs)).integrable (hv.cubic hs).integrable
  have he : Tendsto (fun n => stationaryAt Z g n s - entropyAt Z w n s -
      velocityEntropy (w s) g) atTop (𝓝 0) := by
    have ht := hh.sqrt.const_mul B
    rw [sqrt_zero,mul_zero] at ht
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simp only [Real.norm_eq_abs]
    refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ ht
    filter_upwards [eventually_ge_atTop 2,hh.eventually (Iic_mem_nhds zero_lt_one)] with n hn hn'
    have hx := (law hf.slice hb hγ hn hs).entropy_reference hf.amplitude hf.decay hg hu
    exact hk (n := n) (by omega) _ (finite hP hf hb hγ hn hs) hx hn'
  simpa only [sub_add_cancel,zero_add,add_zero] using
    (he.add_const (velocityEntropy (w s) g)).add hh

theorem point_ae (hP : P.Limit φ u) (hs : 0 ≤ s) :
    Point Z u s ↔ Point Z (version P φ) s := by
  have he : (fun n => entropyAt Z (version P φ) n s) = (fun n => entropyAt Z u n s) :=
    funext fun n => tensor_entropy_congr (Z n s) (version_eq hP hs)
  rw [Point,Point,he]

end Continuation.CompactChaos
end FengWangKac.Boltzmann
