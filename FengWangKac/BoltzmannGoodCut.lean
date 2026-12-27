import FengWangKac.BoltzmannAngleRestriction

/-! # Small angular cutoffs and agreement of the continuum and particle kernels -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann


variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {F G : Configuration n → ℝ}
variable {b : Angular} {f : Velocity → ℝ} {u : ℝ → Velocity → ℝ}
variable {γ L M K R D t s c C a A T : ℝ} {B τ r l δ θ : ℝ} {x y : State n}
variable {S : Set (Configuration n)}
open scoped ENNReal
variable {p : Pair} {σ ω : Direction} {V Ξ : Configuration n} {ε : ℝ}
variable {g : ℝ → ℝ} {v w ξ η : Velocity}
variable {μ : Measure Velocity} {ν ρ : Measure Velocity} {I : Finset (Fin n)}
open JointEntropyPair Sharp
variable {P : Velocity → ℝ} {B' : ℝ}
variable {e : Direction} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {π₀ : Measure Pair} {φ : Velocity → E}
variable {m m' : ℝ → Measure Velocity} {U : Velocity → ℝ}
variable {d e' : Direction} {z : Velocity}
variable {q : Velocity → ℝ} {φ₁ φ₂ : Velocity → ℂ}
variable {b₁ b₂ b₃ : Angular} {ψ : Velocity → ℝ}

structure GoodCut (b : Angular) (ε : ℝ) : Prop where
  folded : b.Folded
  range : ε ∈ Ioc 0 (π/2)
  positive : 0 < truncatedSecond b ε

theorem eventually_good_cut (hb : b.Folded) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), GoodCut b ε := by
  filter_upwards [Ioc_mem_nhdsGT (half_pos pi_pos),
    (truncatedSecond_limit hb).eventually (lt_mem_nhds b.second_pos)] with ε he h
  exact ⟨hb,he,h⟩

theorem Rate.extensionality (h : ∀ x, W x = W' x) : W = W' := by
  cases W
  cases W'
  have he := funext h
  simp only [Rate.mk.injEq]
  exact he

namespace GoodCut

theorem cutoff (h : GoodCut b ε) : (angleCut b ε).Cutoff := by
  have hg := gap_pos h.range.1 h.range.2
  unfold Angular.Cutoff
  rw [angleCut_eq h.positive]
  refine ((b.second_integrable pole).const_mul (gap ε)⁻¹).mono'
    ((truncatedAngle_measurable b ε).comp (measurable_dot pole)).aestronglyMeasurable ?_
  filter_upwards with σ
  rw [Real.norm_of_nonneg (truncatedAngle_nonneg _ _ _),le_inv_mul_iff₀ hg]
  by_cases hz : b (dot pole σ) = 0
  · simp [hz,truncatedAngle,secondWeight]
  rw [truncatedAngle]
  split
  · next hh =>
      have hc := pow_le_pow_left₀ (h.folded _ hz).1 hh 2
      exact mul_le_mul_of_nonneg_right (sub_le_sub_left hc _) (b.nonneg _)
  rw [mul_zero]
  exact b.second_nonneg pole σ

theorem mono (h : GoodCut b ε) (hδ : GoodCut b δ) (he : δ ≤ ε) (c : ℝ) :
    angleCut b ε c ≤ angleCut b δ c := by
  rw [angleCut_eq h.positive,angleCut_eq hδ.positive,truncatedAngle]
  split
  · next hh =>
      exact (if_pos (hh.trans (cos_le_cos_of_nonneg_of_le_pi hδ.range.1.le
        (h.range.2.trans (half_le_self pi_pos.le)) he))).symm.le
  exact truncatedAngle_nonneg _ _ _

theorem full_eq_cutoff (h : GoodCut b ε) : full (angleCut b ε) 0 = Boltzmann.cutoff b 0 ε := by
  apply Rate.extensionality
  rintro ⟨p,σ⟩
  by_cases hz : speed p = 0
  · simp [full,Boltzmann.cutoff,isotropic,hz]
  rw [Boltzmann.cutoff_eq,full_eq hz,full_eq hz,angleCut_eq h.positive]
  simp only [truncatedAngle,Real.rpow_zero,one_mul,le_refl,true_or,and_true]

theorem below (h : GoodCut b ε) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), GoodCut b δ ∧ ∀ c, angleCut b ε c ≤ angleCut b δ c := by
  filter_upwards [eventually_good_cut h.folded,Ioc_mem_nhdsGT h.range.1] with δ hd he
  exact ⟨hd,h.mono hd he.2⟩

end GoodCut

def angleTail (b : Angular) (ε : ℝ) := b.betaTwo - (angleCut b ε).betaTwo

theorem angleTail_nonneg (b : Angular) (ε : ℝ) : 0 ≤ angleTail b ε :=
  sub_nonneg.mpr (Angular.beta_mono (angleCut_le b ε))

theorem angleTail_limit (hb : b.Folded) :
    Tendsto (angleTail b) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  simpa only [sub_self] using (angleCut_limit hb).const_sub b.betaTwo

end FengWangKac.Boltzmann
