import FengWangKac.BoltzmannLocalSolution

/-! # Characterization and uniqueness of the local particle solution -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann


variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {F G : Configuration n → ℝ}
variable {b : Angular} {f : Velocity → ℝ} {u : ℝ → Velocity → ℝ}
variable {γ L M K R D t s c C a A T : ℝ} {B : ℝ → ℝ} {x y : State n}
variable {S : Set (Configuration n)}
open scoped ENNReal
variable {X Y : ℝ → State n} {C' a' : ℝ}

namespace LocalSolution

theorem restrict_eq (hX : LocalSolution W f C a X) (ha : 0 < a)
    (h : LocalFrequency W B) (hn : 2 ≤ n) (ht : 0 ≤ t) (K : ℝ) :
    restrictEnergy K (X t) =
      (h.form hn (pairCap K n)).flow t (restrictEnergy K (X 0)) := by
  have hd : WeakLinear (-(h.form hn (pairCap K n)).op) (fun r => restrictEnergy K (X r)) := by
    intro y r hr
    rw [ContinuousLinearMap.neg_apply,h.restrict_op]
    simp only [restrict_pairing]
    exact hX.derivative K y (Lp.memLp y) r hr
  refine hd.eq_flow (M := ‖upper n C ha‖) ?_ ht
  intro r hr
  refine (restrict_norm _ _).trans (Lp.norm_le_norm_of_ae_le ?_)
  filter_upwards [upper_ae n C ha,(hX.law r hr).bounds] with V hv hb
  rw [hv,Real.norm_of_nonneg hb.1,Real.norm_of_nonneg (hb.1.trans hb.2)]
  exact hb.2

theorem unique (hX : LocalSolution W f C a X) (hY : LocalSolution W f C' a' Y)
    (ha : 0 < a) (ha' : 0 < a') (h : LocalFrequency W B) (hn : 2 ≤ n) (ht : 0 ≤ t) :
    X t = Y t := by
  have he : X 0 = Y 0 := Lp.ext (hX.initial.trans hY.initial.symm)
  refine tendsto_nhds_unique_of_eventuallyEq (restrictEnergy_limit hn (X t))
    (restrictEnergy_limit hn (Y t)) ?_
  filter_upwards with m
  rw [hX.restrict_eq ha h hn ht,hY.restrict_eq ha' h hn ht,he]

theorem portion_eq (hX : LocalSolution W f C a X) (ha : 0 < a)
    (h : LocalFrequency W B) (hn : 2 ≤ n) (ht : 0 ≤ t) (K : ℝ) (hf : GaussianDatum f C' a') :
    (h.form hn (pairCap K n)).flow t (hf.portion K n) =
      (retained (lowEnergy K n) (tensorDensity f))⁻¹ • restrictEnergy K (X t) := by
  have he : X 0 = hf.initial n := Lp.ext (hX.initial.trans (hf.initial_ae n).symm)
  rw [GaussianDatum.portion,map_smul,hX.restrict_eq ha h hn ht,he]

end LocalSolution

theorem hard_particle (hb : b.Cutoff) (hγ : 0 < γ) (hf : GaussianDatum f C a) (hn : 2 ≤ n) :
    ∃ X : ℝ → State n, LocalSolution (full b γ) f C a X ∧
      (∀ t, 0 ≤ t → Tendsto (fun K => ∫ V,
        |hf.boundedFlow hn (hard_bounded hb hγ K) t V - X t V|) atTop (𝓝 0)) ∧
      ∀ Y : ℝ → State n, ∀ C' a', 0 < a' → LocalSolution (full b γ) f C' a' Y →
        ∀ t, 0 ≤ t → X t = Y t := by
  have h := hard_local hb hγ
  have hX := h.solution hn hf
  exact ⟨_,hX,fun _ ht => h.l1 hn ht (upper_envelope n C hf.decay) (hf.initial_mem n),
    fun _ _ _ ha' hY _ ht => hX.unique hY hf.decay ha' h hn ht⟩

end FengWangKac.Boltzmann
