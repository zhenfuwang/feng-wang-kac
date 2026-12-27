import FengWangKac.BoltzmannEntropyAE

/-! # Uniform and Lipschitz bounds for the two logarithms in the entropy -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann

variable {n : ℕ} {i j : Fin n} {W W' : Rate} {L M : ℝ}
variable {F G : Configuration n → ℝ} {x y : State n} {t : ℝ}
variable {b : Angular} {γ ε δ : ℝ}
variable {f : Velocity → ℝ} {a C : ℝ}
variable {S : Set (Configuration n)} {d R : ℝ} {X Y : ℝ → State n}
  {U : ℝ → Configuration n → ℝ}
variable {u : ℝ → Velocity → ℝ} {A : Velocity → ℝ} {k : Fin n}
variable {D : ℝ → Velocity → ℝ} {T s c m : ℝ}

namespace Sector

def particleLog (hs : Sector S R) (hx : Band volume S d M x) : State n :=
  (hx.log_memLp hs.measurable hs.finite).toLp _

def referenceLog (hs : Sector S R) (hr : TimeReference u D a T R c m)
    (ht : t ∈ Icc a T) : State n :=
  (localLog_L2 hs (hr.density t ht) (C := max |log c| |log m|)
    (fun v hv => log_bound hr.floor (hr.bounds t ht v hv))).toLp _

theorem particleLog_ae (hs : Sector S R) (hx : Band volume S d M x) :
    ⇑(hs.particleLog hx) =ᵐ[volume] fun V => log (x V) :=
  (hx.log_memLp hs.measurable hs.finite).coeFn_toLp

theorem referenceLog_ae (hs : Sector S R) (hr : TimeReference u D a T R c m)
    (ht : t ∈ Icc a T) :
    ⇑(hs.referenceLog hr ht) =ᵐ[volume] localLog S (tensorDensity (u t)) :=
  (localLog_L2 hs (hr.density t ht) (C := max |log c| |log m|)
    (fun v hv => log_bound hr.floor (hr.bounds t ht v hv))).coeFn_toLp

theorem particleLog_bound (hs : Sector S R) (hx : Band volume S d M x) :
    ‖hs.particleLog hx‖ ≤ ‖hs.constant (max |log d| |log M|)‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [hs.particleLog_ae hx,hx.log_dominated,hs.constant_ae (max |log d| |log M|)]
    with V hv hb he
  rw [hv,he]
  exact hb.trans (le_abs_self _)

theorem referenceLog_bound (hs : Sector S R) (hr : TimeReference u D a T R c m)
    (ht : t ∈ Icc a T) :
    ‖hs.referenceLog hr ht‖ ≤ ‖hs.constant (n * max |log c| |log m|)‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [hs.referenceLog_ae hr ht,hs.constant_ae (n * max |log c| |log m|)]
    with V hv he
  rw [hv,he,localLog]
  by_cases hy : V ∈ S
  · rw [indicator_of_mem hy,indicator_of_mem hy,log_tensor (hr.density t ht)]
    exact (label_bound (A := fun v => log (u t v)) V (fun i =>
      log_bound hr.floor (hr.bounds t ht _ (hs.bounded V hy i)))).trans (le_abs_self _)
  simp [hy]

theorem particleLog_sub (hs : Sector S R) (hx : Band volume S d M x)
    (hy : Band volume S d M y) :
    ‖hs.particleLog hx - hs.particleLog hy‖ ≤ d⁻¹ * ‖x-y‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [Lp.coeFn_sub (hs.particleLog hx) (hs.particleLog hy),hs.particleLog_ae hx,
    hs.particleLog_ae hy,Lp.coeFn_sub x y,hx.bounds,hy.bounds] with V he hu hv hl hn hm
  rw [he,hl,Pi.sub_apply,Pi.sub_apply,hu,hv,← div_eq_inv_mul]
  by_cases hV : V ∈ S
  · exact log_distance hx.floor (hn.1 hV).1 (hm.1 hV).1
  simp [hn.2 hV,hm.2 hV]

theorem referenceLog_sub (hs : Sector S R) (hr : TimeReference u D a T R c m)
    (ht : t ∈ Icc a T) (hs' : s ∈ Icc a T) :
    ‖hs.referenceLog hr ht - hs.referenceLog hr hs'‖ ≤
      |t-s| * ‖hs.constant (n * (m/c))‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [Lp.coeFn_sub (hs.referenceLog hr ht) (hs.referenceLog hr hs'),
    hs.referenceLog_ae hr ht,hs.referenceLog_ae hr hs',hs.constant_ae (n * (m/c)),
    ae_all_labels (n := n) (hr.difference ht hs')] with V he hu hv hl hn
  rw [he,hl,Pi.sub_apply,hu,hv,localLog,localLog]
  by_cases hV : V ∈ S
  · rw [indicator_of_mem hV,indicator_of_mem hV,indicator_of_mem hV,
      log_tensor (hr.density t ht),log_tensor (hr.density s hs'),← Finset.sum_sub_distrib]
    have hb := label_bound (A := fun v => log (u t v) - log (u s v))
      (C := m * |t-s| / c) V (fun i =>
        (log_distance hr.floor (hr.bounds t ht _ (hs.bounded V hV i)).1
          (hr.bounds s hs' _ (hs.bounded V hV i)).1).trans
          (div_le_div_of_nonneg_right (hn i (hs.bounded V hV i)) hr.floor.le))
    refine hb.trans ?_
    rw [show (n:ℝ) * (m * |t-s| / c) = |t-s| * (n * (m/c)) by ring]
    exact mul_le_mul_of_nonneg_left (le_abs_self _) (abs_nonneg _)
  simp [hV]

theorem entropy_pairing (hs : Sector S R) (hr : TimeReference u D a T R c m)
    (ht : t ∈ Icc a T) (hx : Band volume S d M x) :
    normalizedEntropy x (tensorDensity (u t)) =
      (n:ℝ)⁻¹ * ⟪x,hs.particleLog hx - hs.referenceLog hr ht⟫_ℝ := by
  rw [normalizedEntropy,pairing]
  congr 1
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub (hs.particleLog hx) (hs.referenceLog hr ht),hs.particleLog_ae hx,
    hs.referenceLog_ae hr ht,log_ratio_ae hx (tensorDensity_pos (hr.density t ht).pos)]
    with V he hu hv hl
  rw [he,Pi.sub_apply,hu,hv,hl]
  rfl

end Sector
end FengWangKac.Boltzmann
