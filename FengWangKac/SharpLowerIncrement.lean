import FengWangKac.SharpLowerProductRate

/-! # Uniform control of integrated pair errors with the exact finite-size factor -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ContDiff Topology InnerProductSpace
namespace FengWangKac.Sharp.Lower

variable {n k : ℕ} {F G X Y : Configuration n → ℝ} {a B C D M : ℝ}
open Rosenthal Ghost
variable {r : ℕ} {p l L : ℝ} {f : Velocity → ℝ}
open DualFlux
variable {A : Velocity →L[ℝ] Velocity}
variable {d c : ℝ} {P : ℝ → Configuration n → ℝ} {t T : ℝ} {u : ℝ → Velocity → ℝ}
variable {U H : ℝ}
variable {Y₂ Z₂ : Configuration 2 → ℝ} {K : Velocity × Velocity → ℝ}
  {i j : Fin n} {J : ℝ}
variable {b : InitialBounds} {σ : ℝ → Velocity → DiffusionFrame}
open First
variable {H₁ H₂ : Velocity × Velocity → ℝ}
variable {φ ψ : Velocity → ℝ}
variable {v w : Velocity}

theorem integral_bound {Y : ℝ → ℝ} (ht : 0 ≤ t) (hb : ∀ r ∈ Ioc 0 t, |Y r| ≤ B) :
    |∫ r in Ioc 0 t, Y r| ≤ B*t := by
  have he := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Ioc 0 t)
    (f := Y) measure_Ioc_lt_top (C := B) (by simpa only [Real.norm_eq_abs] using hb)
  rwa [Real.norm_eq_abs,volume_real_Ioc,sub_zero,max_eq_left ht] at he

def Sample.earlier (s : Sample u) (r : ℝ) (hr : r ∈ Ioc 0 s.t) : Sample u :=
  {s with t := r, time := ⟨hr.1.le,hr.2.trans s.time.2⟩}

def increment (u : ℝ → Velocity → ℝ) (φ : Velocity → ℝ) (t : ℝ) :=
  ∫ r in Ioc 0 t, referenceSource u (weakKernel φ) r

theorem Control.increment_bound (h : Control l L D p M J u) (hi : InitialDensity b (u 0))
    (s : Sample u) (ha : Admissible φ) (i : Fin s.n)
    (he : ∀ r, ∀ hr : r ∈ Ioc 0 s.t, |(s.earlier r hr).error (weakKernel φ)| ≤ B) :
    |(s.n:ℝ) * (labelValue s.density φ i - mean (u 0) φ) -
      ((s.n:ℝ)-1) * increment u φ s.t| ≤ B*s.t := by
  obtain ⟨_,_,hk⟩ := ha.kernel
  obtain ⟨hj,hj'⟩ := h.particle s ha i
  have ht := (h.source_continuous hi hk.test).mono
    (Icc_subset_Icc_right (a := 0) s.time.2)
  have hu : IntegrableOn (referenceSource u (weakKernel φ)) (Ioc 0 s.t) :=
    ht.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  rw [hj',increment,← integral_const_mul,← integral_sub hj (hu.const_mul _)]
  refine integral_bound s.time.1 (fun r hr => ?_)
  have hx := he r hr
  rw [h.error_eq (s.earlier r hr) hk.test] at hx
  exact hx

private theorem identify_limit {x y : ℝ} (h : ∀ n : ℕ, 2 ≤ n →
    ∃ z : ℝ, |z-x| ≤ B/n ∧ |(n:ℝ) * z - ((n:ℝ)-1) * y| ≤ C) : x = y := by
  by_contra hne
  have hp := abs_pos.mpr (sub_ne_zero.mpr hne)
  obtain ⟨m,hm⟩ := exists_nat_gt ((B+C+|y|) / |x-y|)
  let n := m+2
  have hn : 2 ≤ n := by omega
  have hn' : 0 < (n:ℝ) := by positivity
  have hn'' : (m:ℝ) ≤ n := by exact_mod_cast (show m ≤ n by omega)
  obtain ⟨z,hz,he⟩ := h n hn
  have h₁ : |(n:ℝ)*(z-x)| ≤ B := by
    rw [abs_mul,abs_of_pos hn',mul_comm]
    exact (le_div_iff₀ hn').mp hz
  have h₂ := (div_lt_iff₀ hp).mp (hm.trans_le hn'')
  rw [← abs_of_pos hn',← abs_mul] at h₂
  rcases lt_or_ge 0 ((n:ℝ)*(x-y)) with h'|h'
  · rw [abs_of_pos h'] at h₂
    linarith only [abs_le.mp h₁,abs_le.mp he,h₂,neg_le_abs y]
  · rw [abs_of_nonpos h'] at h₂
    linarith only [abs_le.mp h₁,abs_le.mp he,h₂,le_abs_self y]

theorem Control.continuum (h : Control l L D p M J u) (hi : InitialDensity b (u 0))
    (ha : Admissible φ) (ht : t ∈ Icc 0 1) :
    mean (u t) φ - mean (u 0) φ = increment u φ t := by
  obtain ⟨B,_,hb⟩ := h.endpoint ha
  obtain ⟨_,_,hk⟩ := ha.kernel
  obtain ⟨C,_,hc⟩ := h.error_bound hk.test
  refine identify_limit (B := B) (C := C*t) (fun n hn => ?_)
  have hn' : 0 < n := by omega
  obtain ⟨P,hP,h₀,_⟩ := hi.exists_unique_weak_kac hn'
  let s : Sample u := ⟨n,hn,t,ht,P,hP,.of_eq h₀⟩
  let i : Fin s.n := ⟨0,s.pos⟩
  refine ⟨labelValue s.density φ i - mean (u 0) φ,?_,
    h.increment_bound hi s ha i (fun r hr => hc _)⟩
  rw [sub_sub_sub_cancel_right]
  exact hb s i

theorem Control.first_correction (h : Control l L D p M J u) (hi : InitialDensity b (u 0))
    (s : Sample u) (ha : Admissible φ) (i : Fin s.n)
    (he : ∀ r, ∀ hr : r ∈ Ioc 0 s.t, |(s.earlier r hr).error (weakKernel φ)| ≤ B) :
    |(s.n:ℝ) * (labelValue s.density φ i - mean s.ref φ) +
      (mean s.ref φ - mean (u 0) φ)| ≤ B*s.t := by
  have ht := h.increment_bound hi s ha i he
  rw [← h.continuum hi ha s.time] at ht
  unfold Sample.ref
  convert ht using 2
  ring

end FengWangKac.Sharp.Lower
