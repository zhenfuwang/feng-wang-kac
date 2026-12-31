import FengWangKac.BoltzmannHSUBalance
import FengWangKac.BoltzmannHSERates

/-! # Uniqueness among mild evolutions with no kinetic energy increase -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann.HSU
open HardRelaxation

variable {f g : Velocity → ℝ} {u : ℝ → Velocity → ℝ}
variable {C c a A B E T t s x y z d δ ε K D L M R r η : ℝ} {n : ℕ}
variable {v w : Velocity} {p : Pair} {σ e : Direction}

variable {u' : ℝ → Velocity → ℝ}

theorem zero_gapCost (hu : Regular u E C a) (hu' : SphereEvolution u' E)
    (h₀ : u 0 =ᵐ[volume] u' 0) (hT : 0 ≤ T) : gapCost (u T) (u' T) ≤ 0 := by
  obtain ⟨_,_,hb⟩ := hu.bounds 0 le_rfl
  have hK : 0 ≤ 2 * budget C a :=
    mul_nonneg (by norm_num) (budget_pos hb.upper_pos hb.decay)
  rw [← zero_mul (exp (2*budget C a*T))]
  refine integral_gronwall (y := fun t => gapCost (u t) (u' t))
    (g := fun t => 2*budget C a*gapCost (u t) (u' t)) hT hK ?_
    (fun _ _ => gapCost_pos _ _) ?_ (ae_of_all _ fun _ => le_rfl)
  · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mpr
      ((gap_time hu.solution hu' T).const_mul _)
  intro s hs
  rw [zero_add]
  exact gap_gronwall hu hu' h₀ hs.1

theorem order_of_gapCost (hf : Finite f) (hg : Finite g) (hk : KineticBound f E)
    (h : gapCost f g ≤ 0) : f ≤ᵐ[volume] g := by
  have hz := (integral_eq_zero_iff_of_nonneg (heavy_pos (hf.gap hg))
    (heavy_gap_int hf hg hk)).mp (le_antisymm h (gapCost_pos _ _))
  filter_upwards [hz] with v hv
  have hp : gap f g v = 0 :=
    (mul_eq_zero.mp hv).resolve_left (weight_pos v).ne'
  exact sub_nonpos.mp ((le_max_left (f v - g v) 0).trans_eq hp)

theorem Regular.unique (hu : Regular u E C a) (hu' : SphereEvolution u' E)
    (h₀ : u 0 =ᵐ[volume] u' 0) (ht : 0 ≤ t) : u t =ᵐ[volume] u' t := by
  have hf := slice_finite hu.solution ht
  have hg := slice_finite hu' ht
  have hk := hu.solution.kinetic t ht
  have hl := hu'.kinetic t ht
  have h := zero_gapCost hu hu' h₀ ht
  have h' := (gapCost_flip hf hg hk hl (hu.energy t ht)).trans h
  exact (order_of_gapCost hf hg hk h).antisymm (order_of_gapCost hg hf hl h')

theorem regular_solution (hu : HSE.Solution f u c C a A) :
    Regular u (HSE.kineticEnergy f) C a := by
  refine ⟨hu.conservative,?_,?_⟩
  · intro t ht
    exact le_of_eq (by simpa only [HSE.kineticEnergy,mul_comm] using (hu.moments ht).energy.symm)
  intro t ht
  obtain ⟨_,_,h⟩ := (hu.strips t ht).curve
  exact ⟨_,_,h.bounds t (right_mem_Icc.mpr ht)⟩

/-- There is a single null set outside which the two mild trajectories
agree at every nonnegative time. -/
theorem simultaneous (hu : HSE.Solution f u c C a A)
    (hu' : SphereEvolution u' (HSE.kineticEnergy f))
    (h₀ : u' 0 =ᵐ[volume] f) :
    ∀ᵐ v, ∀ t, 0 ≤ t → u' t v = u t v := by
  have h : u 0 =ᵐ[volume] u' 0 := by rw [hu.initial]; exact h₀.symm
  have he (n : ℕ) : ∀ᵐ v, ∀ t ∈ Icc (0:ℝ) n, u' t v = u t v := by
    have hT := Nat.cast_nonneg (α := ℝ) n
    have hi := hu.strips n hT
    have hq (t) (ht : t ∈ Icc (0:ℝ) n) : u' t =ᵐ[volume] u t :=
      ((regular_solution hu).unique hu' h ht.1).symm
    have hc := (hu'.equation _ hT).continuous_slices hT hu'.measurable hi.measurable hq hi.interval
    exact uniform_slices hT hu'.measurable hi.measurable hq hc (ae_of_all _ hi.continuous)
  filter_upwards [ae_all_iff.mpr he] with v hv t ht
  exact hv ⌈t⌉₊ _ ⟨ht,Nat.le_ceil _⟩

theorem uniform_gaussians (hu : HSE.Solution f u c C a A)
    (hu' : SphereEvolution u' (HSE.kineticEnergy f))
    (h₀ : u' 0 =ᵐ[volume] f) : GaussianBoundsAE u' c C a A := by
  have h := hu.gaussian
  refine ⟨h.lower_pos,h.upper_pos,h.decay,h.exponent,hu'.measurable,
    fun _ ht => (hu'.kinetic _ ht).mass,?_⟩
  intro t ht
  filter_upwards [simultaneous hu hu' h₀,h.bounds t ht] with v hv hb
  rw [hv t ht]
  exact hb

/-- The hard-sphere theorem for an arbitrary mild evolution satisfying
the mass and energy bounds. No Gaussian estimate or moment higher than
order two is assumed for this evolution. -/
theorem rates_any (hu : SphereEvolution u (HSE.kineticEnergy (u 0)))
    (hf : TwoGaussians (u 0) c C a A) :
    MaxwellianLimit u ∧ ∃ c' C' a' A', GaussianBoundsAE u c' C' a' A' ∧
      (∃ s > (0:ℝ), 0 < kappa s ∧ HSE.Estimates (u 0) u C' a' s) ∧
      ∀ s : ℝ, 0 < s → 2*s ≤ 1 → s < a'/A' → HSE.Estimates (u 0) u C' a' s := by
  have hm := (slice_finite hu (le_refl (0:ℝ))).meas
  have hp : PositiveDensity (u 0) := ⟨hf.pos,(hu.kinetic 0 le_rfl).mass⟩
  obtain ⟨u',c',C',a',A',h⟩ := HSE.continuum hf hm hp
  have hg := uniform_gaussians h hu (EventuallyEq.refl _ _)
  have he : ∀ s : ℝ, 0 < s → 2*s ≤ 1 → s < a'/A' → HSE.Estimates (u 0) u C' a' s :=
    fun _ hs hs' ha => hard_spheres_from_gaussians hg hu.equation hs hs' ha
  obtain ⟨s,hs,hs',ha⟩ := h.admissible
  exact ⟨limit_ae hg hu.equation,c',C',a',A',hg,
    ⟨s,hs,div_pos hs (by linarith only [hs']),he s hs hs' ha⟩,he⟩

end FengWangKac.Boltzmann.HSU
