import FengWangKac.BoltzmannHSEwTime

/-! # Propagation of the weighted information on stopped intervals -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Fisher.Weighted
open JointEntropyPair Sharp Sums InformationTheory LongTime
open Appendix Appendix.Regularized Appendix.Regularized.Transport

variable {c C a A L B K M R T r s t d δ ε τ γ l D ν₀ Λ α : ℝ}
variable {c' C' a' A' L' : ℝ}
variable {f g : Velocity → ℝ} {v w : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n k j : ℕ} {p : Pair} {σ : Direction}
open Approximation
variable {ψ : Velocity → ℝ} {m : ℕ} {seq seq' : ℕ → Velocity → ℝ}

theorem WorkBound.exponential (hw : WorkBound b γ ν₀ K m)
    (hu : LogSolution b γ u T c C a A L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hγ : VerySoft γ)
    (hc : ∀ t ∈ Icc 0 T, charge K m (u t) ≤ B * (1 + info (u t)))
    (ht : t ∈ Icc 0 T) :
    1 + info (u t) ≤ (1 + info (u 0)) * exp ((B+1)*t) := by
  let H (s : ℝ) := 1 + info (u s)
  let M := B + 1
  have hs : ContinuousOn H (Icc 0 t) :=
    continuousOn_const.add ((info_continuous hu).mono (Icc_subset_Icc_right ht.2))
  have he : Continuous (fun s : ℝ => exp (M*s)) := by fun_prop
  obtain ⟨r,hr,hh⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr ht.1)
    (hs.div he.continuousOn (fun s _ => (exp_pos _).ne'))
  rcases hr.1.eq_or_lt with h0|hr'
  · have h : H t / exp (M*t) ≤ H r / exp (M*r) := hh (right_mem_Icc.mpr ht.1)
    rw [← h0,mul_zero,exp_zero,div_one] at h
    exact (div_le_iff₀ (exp_pos _)).mp h
  exfalso
  let J (s : ℝ) := H r / exp (M*r) * exp (M*s)
  have hj : HasDerivAt J (M * H r) r := by
    have h := (((hasDerivAt_id' r).const_mul M).exp).const_mul (H r / exp (M*r))
    convert h using 1
    field_simp
  have hm : ∀ᶠ s in 𝓝[<] r, J r - J s ≤ info (u r) - info (u s) := by
    filter_upwards [Ico_mem_nhdsLT hr'] with s h
    have hh' : H s / exp (M*s) ≤ H r / exp (M*r) := hh ⟨h.1,h.2.le.trans hr.2⟩
    have hs' : H s ≤ J s := (div_le_iff₀ (exp_pos _)).mp hh'
    have hJ : J r = H r := div_mul_cancel₀ _ (exp_pos _).ne'
    rw [hJ]
    unfold H at *
    linarith only [hs']
  have hr₀ : r ∈ Ioc 0 T := ⟨hr',hr.2.trans ht.2⟩
  have hh' := (hw.comparison hu hb hγ hr₀ hj hm).trans (hc r (Ioc_subset_Icc_self hr₀))
  unfold M H at hh'
  linarith only [hh',info_nonneg (u r)]

theorem information_nonnegative (f : Velocity → ℝ) : 0 ≤ information f :=
  mul_nonneg (by norm_num) (integral_nonneg fun _ => sq_nonneg _)

def coefficient (b : Angular) (γ K : ℝ) (m : ℕ) (f : Velocity → ℝ) (T : ℝ) :=
  |K| * (1 + information f)^m * (1 + |Continuation.cap b γ f T 1|)^m

theorem coefficient_nonneg (b : Angular) (γ K : ℝ) (m : ℕ) (f : Velocity → ℝ) (T : ℝ) :
    0 ≤ coefficient b γ K m f T := by
  have := information_nonnegative f
  unfold coefficient
  positivity

theorem charge_bound (hu : LogSolution b γ u τ c C a A L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hγ : VerySoft γ)
    (hg : SphereGap (unfolded b) Λ) (hd : γ^2 ≤ 4*Λ)
    (hT : τ ≤ T) (K : ℝ) (m : ℕ) (t) (ht : t ∈ Icc 0 τ) :
    charge K m (u t) ≤ coefficient b γ K m (u 0) T * (1 + info (u t)) := by
  have hi : information (u t) ≤ information (u 0) :=
    regular_antitone hu hb hγ hg hd (left_mem_Icc.mpr hu.time) ht ht.1
  have hj : Relaxation.moment 4 (u t) ≤ |Continuation.cap b γ (u 0) T 1| :=
    (Continuation.moments hu hb hγ hg hd hT 1 _ ht).trans (le_abs_self _)
  have hi₀ := information_nonnegative (u 0)
  have hi' := information_nonnegative (u t)
  have hm := Relaxation.moment_nonneg (hu.slice _ ht).density 4
  have hp := info_nonneg (u t)
  unfold charge coefficient
  gcongr
  exact le_abs_self _

def capacity (b : Angular) (γ K : ℝ) (m : ℕ) (f : Velocity → ℝ) (T : ℝ) :=
  (1 + info f) * exp ((coefficient b γ K m f T + 1)*T)

/-- The constant uses only the initial information, the initial weighted
information, polynomial moment bounds and the collision kernel. -/
theorem WorkBound.propagate (hw : WorkBound b γ ν₀ K m)
    (hu : LogSolution b γ u τ c C a A L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hγ : VerySoft γ)
    (hg : SphereGap (unfolded b) Λ) (hd : γ^2 ≤ 4*Λ)
    (hT : τ ≤ T) (ht : t ∈ Icc 0 τ) :
    info (u t) ≤ capacity b γ K m (u 0) T := by
  have hi := info_nonneg (u 0)
  have hc := coefficient_nonneg b γ K m (u 0) T
  refine (le_add_of_nonneg_left zero_le_one).trans
    ((hw.exponential hu hb hγ (charge_bound hu hb hγ hg hd hT K m) ht).trans ?_)
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (ht.2.trans hT) (add_nonneg hc zero_le_one)))
    (add_nonneg zero_le_one hi)

end FengWangKac.Boltzmann.Fisher.Weighted
