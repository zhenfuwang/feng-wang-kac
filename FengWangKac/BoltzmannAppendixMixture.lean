import FengWangKac.BoltzmannAppendixRelative

/-! # Uniform pointwise estimates for convex mixtures of initial densities -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace Appendix
open JointEntropyPair Sharp Sharp.Rosenthal Sums InformationTheory
open scoped ContDiff

variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α r s t d δ ε τ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {H J : ℝ → ℝ} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n}
variable {Z : ∀ n, ℝ → State n}
variable {x₀ y₀ z ξ η : Velocity} {h h₀ g₀ f₀ : Velocity → ℝ}
variable {D' U U' V₀ B' σ₀ σ₁ α₀ L₀ L₁ L₂ R₀ t₀ T₀ : ℝ}
variable {k₀ m₀ j₀ : ℕ} {u₀ : ℝ → Velocity → ℝ}

def mix (δ : ℝ) (f g : Velocity → ℝ) (v : Velocity) := (1-δ)*f v + δ*g v

theorem mix_density (hf : PositiveDensity f) (hg : PositiveDensity g) (he : δ ∈ Icc (0:ℝ) 1) :
    PositiveDensity (mix δ f g) := by
  refine ⟨fun v => ?_,?_⟩
  · by_cases h : δ = 1
    · simpa [mix,h] using hg.pos v
    exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr (lt_of_le_of_ne he.2 h)) (hf.pos v))
      (mul_nonneg he.1 (hg.pos v).le)
  unfold mix
  rw [integral_add (hf.integrable.const_mul _) (hg.integrable.const_mul _),
    integral_const_mul,integral_const_mul,hf.mass,hg.mass]
  ring

theorem mix_upper (he : δ ∈ Icc (0:ℝ) 1) (hf : f v ≤ B) (hg : g v ≤ B) :
    mix δ f g v ≤ B :=
  (add_le_add (mul_le_mul_of_nonneg_left hf (sub_nonneg.mpr he.2))
    (mul_le_mul_of_nonneg_left hg he.1)).trans_eq (by ring)

theorem mix_lower (hf : TwoGaussians f c C a A) (hg : PositiveDensity g)
    (he : δ ∈ Icc (0:ℝ) (1/2)) (v : Velocity) :
    bell (c/2) A v ≤ mix δ f g v := by
  have hp : 0 ≤ bell c A v := mul_nonneg hf.lower_pos.le (exp_pos _).le
  have hd : 1/2 ≤ 1-δ := by linarith [he.2]
  refine le_trans (b := 1/2 * bell c A v) (by unfold bell; exact le_of_eq (by ring)) ?_
  exact (mul_le_mul hd (hf.lower v) hp (by linarith)).trans
    (le_add_of_nonneg_right (mul_nonneg he.1 (hg.pos v).le))

theorem Relative.mix (hf : Relative f L M) (hg : Relative g L M)
    (he : δ ∈ Icc (0:ℝ) 1) : Relative (mix δ f g) L M :=
  (hf.scale (sub_nonneg.mpr he.2)).add (hg.scale he.1)

theorem Relative.datum (hf : Relative f L M) (hd : PositiveDensity f) (hc : 0 < C)
    (ha : 0 < a) (hu : ∀ v, f v ≤ bell C a v) :
    Datum f C a (max L (M+L^2)) := by
  obtain ⟨h₁,h₂⟩ := Packets.log_derivatives hf.smooth hd.pos hf.first hf.second
  have hl : 0 ≤ L := by simpa [bracket] using (norm_nonneg _).trans (h₁ 0)
  refine ⟨hd,hf.smooth,hc,ha,hl.trans (le_max_left _ _),hu,fun v => ?_,fun v => ?_⟩
  · exact (h₁ v).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (bracket_pos v).le)
  exact (h₂ v).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))

theorem Datum.mix (hf : Datum f C a L) (hg : Datum g C' a' L') (he : δ ∈ Icc (0:ℝ) 1) :
    Datum (mix δ f g) (max C C') (min a a')
      (max (max L L') (max (L+L^2) (L'+L'^2) + (max L L')^2)) := by
  have hr := hf.relative.mono (le_max_left L L') (le_max_left (L+L^2) (L'+L'^2))
  have hs := hg.relative.mono (le_max_right L L') (le_max_right (L+L^2) (L'+L'^2))
  refine (hr.mix hs he).datum (mix_density hf.density hg.density he)
    (hf.amplitude.trans_le (le_max_left _ _)) (lt_min hf.decay hg.decay) (fun v => ?_)
  exact mix_upper he ((hf.upper v).trans
    (bell_mono hf.amplitude.le (le_max_left _ _) (min_le_left _ _) v)) ((hg.upper v).trans
    (bell_mono hg.amplitude.le (le_max_right _ _) (min_le_right _ _) v))

end Appendix

end FengWangKac.Boltzmann
