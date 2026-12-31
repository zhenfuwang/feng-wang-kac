import FengWangKac.BoltzmannHSUanShell

/-! # Local averages and pullback of a bounded velocity test -/
noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal Topology InnerProductSpace ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity.Comparison
open Fisher Fisher.Temporal JointEntropyPair Sharp Sums Appendix LongTime
open Appendix.ClassicalUpgrade

variable {c C a A L B K M R U T t s d δ ε τ γ l D ν₀ κ η ρ θ Λ H I : ℝ}
variable {f g h ψ ϕ : Velocity → ℝ} {v w : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n m r k j : ℕ} {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {W : Rate} {α q x y z F G r₀ : ℝ}
variable {X : Spin} {P : Spin × Velocity → ℝ} {p : Pair} {e : Event}
variable {Z Φ : ℝ → ℝ}

structure UnitTest (ϕ : Velocity → ℝ) : Prop where
  meas : Measurable ϕ
  range : ∀ v, ϕ v ∈ Icc (0:ℝ) 1

structure Smoothing (g : Velocity → ℝ) (K M : ℝ) : Prop where
  smooth : ContDiff ℝ 2 g
  range : ∀ v, g v ∈ Icc (0:ℝ) K
  int : Integrable g
  mass : (∫ v, g v) = M

theorem smoothing_kernel (n : ℕ) (hd : 0 < δ) : Smoothing (kernel n δ) (scale n δ) 1 :=
  ⟨kernel_smooth _ _,kernel_range n hd,kernel_int n hd,kernel_mass n hd⟩

theorem smoothing_shell (n : ℕ) (hd : 0 < δ) :
    Smoothing (shell n δ) (scale (n+1) δ) (shellMass n) :=
  ⟨shell_smooth _ _,shell_range n hd,shell_int n hd,shell_mass n hd⟩

theorem density_slice (hf : LogSlice h c C a A L) : Density h :=
  ⟨hf.continuous.measurable,fun _ => (hf.density.pos _).le,hf.density.integrable,hf.density.mass⟩

def spread (g h : Velocity → ℝ) (w : Velocity) := ∫ v, g (w-v)*h v

def pull (g ϕ : Velocity → ℝ) (v : Velocity) := ∫ w, ϕ w * g (w-v)

theorem Smoothing.spread_meas (hg : Smoothing g K M) (hh : Measurable h) :
    Measurable (spread g h) :=
  (((hg.smooth.continuous.measurable.comp (measurable_fst.sub measurable_snd)).mul
    (hh.comp measurable_snd)).stronglyMeasurable.integral_prod_right' (ν := volume)).measurable

theorem Smoothing.pull_meas (hg : Smoothing g K M) (ha : UnitTest ϕ) :
    Measurable (pull g ϕ) :=
  (((ha.meas.comp measurable_snd).mul
    (hg.smooth.continuous.measurable.comp (measurable_snd.sub measurable_fst))).stronglyMeasurable.integral_prod_right'
      (ν := volume)).measurable

theorem Smoothing.spread_bound (hg : Smoothing g K M) (hh : Density h) (w : Velocity) :
    Expected volume (fun v => g (w-v)*h v) K := by
  have hK := (hg.range 0).1.trans (hg.range 0).2
  have hi : Expected volume h 1 := ⟨hh.integrable,hh.mass.le⟩
  rw [← mul_one K]
  refine (hi.scale hK).mono ((hg.smooth.continuous.measurable.comp
    (measurable_const.sub measurable_id)).mul hh.measurable)
    (fun _ => mul_nonneg (hg.range _).1 (hh.nonneg _)) ?_
  exact fun v => mul_le_mul_of_nonneg_right (hg.range _).2 (hh.nonneg _)

theorem Smoothing.spread_range (hg : Smoothing g K M) (hh : Density h) (w : Velocity) :
    spread g h w ∈ Icc (0:ℝ) K :=
  ⟨integral_nonneg fun _ => mul_nonneg (hg.range _).1 (hh.nonneg _),(hg.spread_bound hh w).le⟩

theorem Smoothing.pull_bound (hg : Smoothing g K M) (ha : UnitTest ϕ) (v : Velocity) :
    Expected volume (fun w => ϕ w * g (w-v)) M := by
  have hi : Expected volume (fun w => g (w-v)) M := by
    simp only [sub_eq_add_neg]
    exact ⟨hg.int.comp_add_right _,by rw [integral_add_right_eq_self]; exact hg.mass.le⟩
  exact hi.mono (ha.meas.mul (hg.smooth.continuous.measurable.comp
    (measurable_id.sub measurable_const))) (fun _ => mul_nonneg (ha.range _).1 (hg.range _).1)
    (fun v => mul_le_of_le_one_left (hg.range _).1 (ha.range _).2)

theorem Smoothing.pull_range (hg : Smoothing g K M) (ha : UnitTest ϕ) (v : Velocity) :
    pull g ϕ v ∈ Icc (0:ℝ) M :=
  ⟨integral_nonneg fun _ => mul_nonneg (ha.range _).1 (hg.range _).1,(hg.pull_bound ha v).le⟩

theorem Smoothing.unit (hg : Smoothing g K 1) (ha : UnitTest ϕ) : UnitTest (pull g ϕ) :=
  ⟨hg.pull_meas ha,hg.pull_range ha⟩

theorem Smoothing.pull_difference (hg : Smoothing g K M) (ha : UnitTest ϕ)
    (v w : Velocity) :
    pull g ϕ v - pull g ϕ w = ∫ y, ϕ y * (g (y-v)-g (y-w)) := by
  rw [pull,pull,← integral_sub (hg.pull_bound ha v).integrable (hg.pull_bound ha w).integrable]
  simp only [mul_sub]

end FengWangKac.Boltzmann.Continuation.Viscosity.Comparison
