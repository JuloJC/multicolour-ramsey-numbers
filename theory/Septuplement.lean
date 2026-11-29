/-
  SEPTUPLEMENT : les trois bornes (autre couleur, couleur P, couleur Q) — vérification formelle en Lean 4 + Mathlib.
  Julien Courties et Claude, 29 novembre 2026.

  CADRE.  N est un entier premier avec 7. Une coloration de 7N sommets (numérotés 0, 1, …, 7N − 1) est donnée par la
  couleur `col D` de chaque longueur D (0 < D < 7N) : l'arête {x, y} a la couleur de |x − y|. C'est un « atome »
  d'atomes.txt. Un sommet x a une CLASSE x mod 7 et un RESTE x mod N. On fixe une couleur c.

  • `CliqueG S` : S est une clique de la couleur c (toutes les distances deux à deux ont la couleur c).
  • `AdjH r r'` : les restes r ≠ r' sont reliés dans le graphe H : il existe une longueur D de couleur c, de reste
    non nul, dont la classe n'est ni 3 ni 4, et dont le reste modulo N est la différence des deux restes.
    `CliqueH T` : T est une clique de H. On suppose que toute clique de H a au plus w sommets.

  LES TROIS BORNES, pour une clique S de la couleur c :
    `fait_autre` : si aucune longueur de couleur c n'a un reste nul ni une classe 3 ou 4, alors |S| ≤ w.
    `fait_P`     : si les longueurs de couleur c de reste nul ont toutes la classe 3 ou 4, et celles de reste non nul
                   jamais la classe 3 ou 4, alors |S| ≤ max(w + 1, 4). (Avec w = 2, c'est-à-dire une couleur P de
                   limite 3, la borne 4 est atteinte : le septuplement exige donc une couleur P de limite 4 au moins.)
    `fait_Q`     : si les longueurs de couleur c de reste nul ont toutes la classe 1, 2, 5 ou 6, alors |S| ≤ 3w.

  Dans le septuplement d'un atome (Septuplement.txt), H est le graphe de la couleur c dans l'atome de départ, donc
  w ≤ limite − 1 : une autre couleur garde sa limite, P passe de k à k + 1 (pour k ≥ 4), Q passe de j à 3j − 2. Ce fichier ne dit rien
  d'un atome en particulier : il certifie le RAISONNEMENT. Pour un atome donné, il reste à constater que les hypothèses
  sont remplies (une lecture de la suite de chiffres) et que H n'a pas de clique trop grande (c'est l'atome de départ).
-/
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Tactic.LinearCombination

open Finset

namespace Septuplement

/-- L'écart |x − y| entre deux sommets. -/
def ecart (x y : ℕ) : ℕ := x - y + (y - x)

lemma ecart_comm (x y : ℕ) : ecart x y = ecart y x := by unfold ecart; omega

/-- Remplace les classes x % 7 par des variables bornées (pour alléger omega). -/
syntax "cls " term,+ : tactic
macro_rules
  | `(tactic| cls $x:term) => `(tactic| (have := Nat.mod_lt $x (by norm_num : 0 < 7); generalize $x % 7 = k at *))
  | `(tactic| cls $x:term, $xs:term,*) => `(tactic| (cls $x; cls $xs,*))

/-- Le reste de x − y modulo N, quand y ≤ x. -/
lemma sub_mod_formule (N x y : ℕ) (hN : 0 < N) (h : y ≤ x) :
    (x - y) % N = (x % N + N - y % N) % N := by
  have hx := Nat.div_add_mod x N
  have hy := Nat.div_add_mod y N
  have hym : y % N < N := Nat.mod_lt _ hN
  have hq : y / N ≤ x / N := Nat.div_le_div_right h
  have hle : N * (y / N) ≤ N * (x / N) := Nat.mul_le_mul_left N hq
  have hsub : N * (x / N - y / N) = N * (x / N) - N * (y / N) := Nat.mul_sub ..
  have e : x % N + N - y % N + N * (x / N - y / N) = (x - y) + N * 1 := by omega
  calc (x - y) % N = ((x - y) + N * 1) % N := by rw [Nat.add_mul_mod_self_left]
    _ = (x % N + N - y % N + N * (x / N - y / N)) % N := by rw [e]
    _ = (x % N + N - y % N) % N := by rw [Nat.add_mul_mod_self_left]

/-- Deux sommets de même classe et de même reste sont égaux (7 et N premiers entre eux). -/
lemma crt (N : ℕ) (h7 : Nat.Coprime 7 N) {x y : ℕ} (hx : x < 7 * N) (hy : y < 7 * N)
    (h1 : x % 7 = y % 7) (h2 : x % N = y % N) : x = y := by
  wlog h : y ≤ x generalizing x y
  · exact (this hy hx h1.symm h2.symm (by omega)).symm
  have d7 : 7 ∣ x - y := (Nat.modEq_iff_dvd' h).mp h1.symm
  have dN : N ∣ x - y := (Nat.modEq_iff_dvd' h).mp h2.symm
  have hd : 7 * N ∣ x - y := Nat.Coprime.mul_dvd_of_dvd_of_dvd h7 d7 dN
  have : x - y = 0 := Nat.eq_zero_of_dvd_of_lt hd (by omega)
  omega

/-- L'écart de classes, de y vers x. -/
def dcl (x y : ℕ) : ℕ := (x % 7 + 7 - y % 7) % 7

lemma cl034 {x y : ℕ} (h : ecart x y % 7 ≠ 0 ∧ ecart x y % 7 ≠ 3 ∧ ecart x y % 7 ≠ 4) :
    dcl x y ≠ 0 ∧ dcl x y ≠ 3 ∧ dcl x y ≠ 4 := by unfold ecart at h; unfold dcl; omega
lemma cl34 {x y : ℕ} (h : ecart x y % 7 ≠ 3 ∧ ecart x y % 7 ≠ 4) : dcl x y ≠ 3 ∧ dcl x y ≠ 4 := by
  unfold ecart at h; unfold dcl; omega
lemma cl34' {x y : ℕ} (h : dcl x y ≠ 3 ∧ dcl x y ≠ 4) : ecart x y % 7 ≠ 3 ∧ ecart x y % 7 ≠ 4 := by
  unfold dcl at h; unfold ecart; omega
lemma cl34eq {x y : ℕ} (h : ecart x y % 7 = 3 ∨ ecart x y % 7 = 4) : dcl x y = 3 ∨ dcl x y = 4 := by
  unfold ecart at h; unfold dcl; omega

/-- Le fait arithmétique au cœur de `fait_P` : deux restes doubles (classes écartées de 3) excluent tout autre reste
(vérifié par énumération des 7^5 cas). -/
lemma cinq_classes : ∀ a1 b1 a2 b2 z : Fin 7, ¬ (
    ((a1.val + 7 - b1.val) % 7 = 3 ∨ (a1.val + 7 - b1.val) % 7 = 4) ∧
    ((a2.val + 7 - b2.val) % 7 = 3 ∨ (a2.val + 7 - b2.val) % 7 = 4) ∧
    ((a1.val + 7 - a2.val) % 7 ≠ 3 ∧ (a1.val + 7 - a2.val) % 7 ≠ 4) ∧
    ((a1.val + 7 - b2.val) % 7 ≠ 3 ∧ (a1.val + 7 - b2.val) % 7 ≠ 4) ∧
    ((b1.val + 7 - a2.val) % 7 ≠ 3 ∧ (b1.val + 7 - a2.val) % 7 ≠ 4) ∧
    ((b1.val + 7 - b2.val) % 7 ≠ 3 ∧ (b1.val + 7 - b2.val) % 7 ≠ 4) ∧
    ((z.val + 7 - a1.val) % 7 ≠ 3 ∧ (z.val + 7 - a1.val) % 7 ≠ 4) ∧
    ((z.val + 7 - b1.val) % 7 ≠ 3 ∧ (z.val + 7 - b1.val) % 7 ≠ 4) ∧
    ((z.val + 7 - a2.val) % 7 ≠ 3 ∧ (z.val + 7 - a2.val) % 7 ≠ 4) ∧
    ((z.val + 7 - b2.val) % 7 ≠ 3 ∧ (z.val + 7 - b2.val) % 7 ≠ 4)) := by decide

variable (N c : ℕ) (col : ℕ → ℕ)

/-- Deux restes r, r′ sont reliés dans H. -/
def AdjH (r r' : ℕ) : Prop :=
  ∃ D, 0 < D ∧ D < 7 * N ∧ D % N ≠ 0 ∧ D % 7 ≠ 3 ∧ D % 7 ≠ 4 ∧ col D = c ∧
    (D % N = (r + N - r') % N ∨ D % N = (r' + N - r) % N)

/-- S est une clique de la couleur c dans la coloration de 7N sommets. -/
def CliqueG (S : Finset ℕ) : Prop :=
  (∀ x ∈ S, x < 7 * N) ∧ ∀ x ∈ S, ∀ y ∈ S, x ≠ y → col (ecart x y) = c

/-- T est une clique de H. -/
def CliqueH (T : Finset ℕ) : Prop :=
  (∀ r ∈ T, r < N) ∧ ∀ r ∈ T, ∀ r' ∈ T, r ≠ r' → AdjH N c col r r'

lemma adjH_symm {r r' : ℕ} (h : AdjH N c col r r') : AdjH N c col r' r := by
  obtain ⟨D, h0, h7, hN0, h3, h4, hc, hor⟩ := h
  exact ⟨D, h0, h7, hN0, h3, h4, hc, hor.symm⟩

/-- Deux sommets de restes différents, à une distance de couleur c dont la classe n'est ni 3 ni 4 :
leurs restes sont reliés dans H. -/
lemma adj_of_pair (hN : 0 < N) (S : Finset ℕ) (hS : CliqueG N c col S) {x y : ℕ}
    (hx : x ∈ S) (hy : y ∈ S) (hr : x % N ≠ y % N)
    (h3 : ecart x y % 7 ≠ 3) (h4 : ecart x y % 7 ≠ 4) :
    AdjH N c col (x % N) (y % N) := by
  obtain ⟨hlt, hcl⟩ := hS
  have hxy : x ≠ y := fun h => hr (by rw [h])
  have hcol := hcl x hx y hy hxy
  have hxl := hlt x hx
  have hyl := hlt y hy
  refine ⟨ecart x y, by unfold ecart; omega, by unfold ecart; omega, ?_, h3, h4, hcol, ?_⟩
  · intro h0
    apply hr
    rcases Nat.lt_or_gt_of_ne hxy with h | h
    · have e : ecart x y = y - x := by unfold ecart; omega
      rw [e] at h0
      exact (Nat.modEq_iff_dvd' h.le).mpr (Nat.dvd_of_mod_eq_zero h0)
    · have e : ecart x y = x - y := by unfold ecart; omega
      rw [e] at h0
      exact ((Nat.modEq_iff_dvd' h.le).mpr (Nat.dvd_of_mod_eq_zero h0)).symm
  · rcases Nat.lt_or_gt_of_ne hxy with h | h
    · right
      have e : ecart x y = y - x := by unfold ecart; omega
      rw [e]; exact sub_mod_formule N y x hN h.le
    · left
      have e : ecart x y = x - y := by unfold ecart; omega
      rw [e]; exact sub_mod_formule N x y hN h.le

/-- Deux sommets différents de même reste : leur écart a un reste nul modulo N. -/
lemma ecart_mod_zero (S : Finset ℕ) (hS : CliqueG N c col S) {x y : ℕ}
    (hx : x ∈ S) (hy : y ∈ S) (hxy : x ≠ y) (hr : x % N = y % N) :
    ecart x y % N = 0 ∧ 0 < ecart x y ∧ ecart x y < 7 * N ∧ col (ecart x y) = c := by
  obtain ⟨hlt, hcl⟩ := hS
  have hcol := hcl x hx y hy hxy
  have hxl := hlt x hx
  have hyl := hlt y hy
  refine ⟨?_, by unfold ecart; omega, by unfold ecart; omega, hcol⟩
  rcases Nat.lt_or_gt_of_ne hxy with h | h
  · have e : ecart x y = y - x := by unfold ecart; omega
    rw [e]; exact Nat.sub_mod_eq_zero_of_mod_eq hr.symm
  · have e : ecart x y = x - y := by unfold ecart; omega
    rw [e]; exact Nat.sub_mod_eq_zero_of_mod_eq hr

/-- Les sommets de S de reste r. -/
def Fib (S : Finset ℕ) (r : ℕ) : Finset ℕ := S.filter (fun x => x % N = r)

/-- Dans une clique, les sommets de même reste ont des classes différentes. -/
lemma classes_distinctes (h7 : Nat.Coprime 7 N) (S : Finset ℕ) (hS : CliqueG N c col S)
    {r x y : ℕ} (hx : x ∈ Fib N S r) (hy : y ∈ Fib N S r) (hxy : x ≠ y) : x % 7 ≠ y % 7 := by
  intro h
  obtain ⟨hxS, hxr⟩ := Finset.mem_filter.mp hx
  obtain ⟨hyS, hyr⟩ := Finset.mem_filter.mp hy
  exact hxy (crt N h7 (hS.1 x hxS) (hS.1 y hyS) h (hxr.trans hyr.symm))

/-- Les restes des sommets d'une clique sont des restes (plus petits que N). -/
lemma restes_lt (hN : 0 < N) (S : Finset ℕ) :
    ∀ r ∈ S.image (fun x => x % N), r < N := by
  intro r hr
  obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hr
  exact Nat.mod_lt _ hN

-- ====================================================================================== l'autre couleur
/-- **Autre couleur.** Si aucune longueur de couleur c n'a un reste nul, ni la classe 3 ou 4, alors |S| ≤ w. -/
theorem fait_autre (hN : 0 < N)
    (hO : ∀ D, 0 < D → D < 7 * N → col D = c → D % N ≠ 0 ∧ D % 7 ≠ 3 ∧ D % 7 ≠ 4)
    (w : ℕ) (hH : ∀ T : Finset ℕ, CliqueH N c col T → T.card ≤ w)
    (S : Finset ℕ) (hS : CliqueG N c col S) : S.card ≤ w := by
  have hinj : Set.InjOn (fun x => x % N) (S : Set ℕ) := by
    intro x hx y hy hr
    by_contra hxy
    obtain ⟨h0, hpos, hlt, hcol⟩ := ecart_mod_zero N c col S hS hx hy hxy hr
    exact (hO _ hpos hlt hcol).1 h0
  have hcl : CliqueH N c col (S.image (fun x => x % N)) := by
    refine ⟨restes_lt N hN S, ?_⟩
    intro r hr r' hr' hne
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hr
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hr'
    have hxy : x ≠ y := fun h => hne (by rw [h])
    have hcol := hS.2 x hx y hy hxy
    have hpos : 0 < ecart x y := by have := hS.1 x hx; have := hS.1 y hy; unfold ecart; omega
    have hlt : ecart x y < 7 * N := by have := hS.1 x hx; have := hS.1 y hy; unfold ecart; omega
    obtain ⟨_, h3, h4⟩ := hO _ hpos hlt hcol
    exact adj_of_pair N c col hN S hS hx hy hne h3 h4
  have := hH _ hcl
  rwa [Finset.card_image_of_injOn hinj] at this

-- ====================================================================================== la couleur P
/-- **Couleur P.** Les longueurs de couleur c de reste nul ont la classe 3 ou 4 ; celles de reste non nul n'ont
jamais la classe 3 ou 4. Alors |S| ≤ max (w + 1) 4 (et donc ≤ w + 1 dès que w ≥ 3). -/
theorem fait_P (hN : 0 < N)
    (hP0 : ∀ D, 0 < D → D < 7 * N → col D = c → D % N = 0 → D % 7 = 3 ∨ D % 7 = 4)
    (hP1 : ∀ D, 0 < D → D < 7 * N → col D = c → D % N ≠ 0 → D % 7 ≠ 3 ∧ D % 7 ≠ 4)
    (w : ℕ) (hH : ∀ T : Finset ℕ, CliqueH N c col T → T.card ≤ w)
    (S : Finset ℕ) (hS : CliqueG N c col S) : S.card ≤ max (w + 1) 4 := by
  classical
  -- deux sommets de restes différents : classes non écartées de 3, et restes reliés dans H
  have hdiff : ∀ x ∈ S, ∀ y ∈ S, x % N ≠ y % N →
      (ecart x y % 7 ≠ 3 ∧ ecart x y % 7 ≠ 4) ∧ AdjH N c col (x % N) (y % N) := by
    intro x hx y hy hr
    have hxy : x ≠ y := fun h => hr (by rw [h])
    have hcol := hS.2 x hx y hy hxy
    have hpos : 0 < ecart x y := by have := hS.1 x hx; have := hS.1 y hy; unfold ecart; omega
    have hlt : ecart x y < 7 * N := by have := hS.1 x hx; have := hS.1 y hy; unfold ecart; omega
    have hN0 : ecart x y % N ≠ 0 := by
      intro h0
      apply hr
      rcases Nat.lt_or_gt_of_ne hxy with h | h
      · have e : ecart x y = y - x := by unfold ecart; omega
        rw [e] at h0
        exact (Nat.modEq_iff_dvd' h.le).mpr (Nat.dvd_of_mod_eq_zero h0)
      · have e : ecart x y = x - y := by unfold ecart; omega
        rw [e] at h0
        exact ((Nat.modEq_iff_dvd' h.le).mpr (Nat.dvd_of_mod_eq_zero h0)).symm
    have h34 := hP1 _ hpos hlt hcol hN0
    exact ⟨h34, adj_of_pair N c col hN S hS hx hy hr h34.1 h34.2⟩
  -- deux sommets différents de même reste : classes écartées de 3
  have hsame : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → x % N = y % N → ecart x y % 7 = 3 ∨ ecart x y % 7 = 4 := by
    intro x hx y hy hxy hr
    obtain ⟨h0, hpos, hlt, hcol⟩ := ecart_mod_zero N c col S hS hx hy hxy hr
    exact hP0 _ hpos hlt hcol h0
  set R := S.image (fun x => x % N) with hR
  have hcl : CliqueH N c col R := by
    refine ⟨restes_lt N hN S, ?_⟩
    intro r hr r' hr' hne
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hr
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hr'
    exact (hdiff x hx y hy hne).2
  have hRw := hH _ hcl
  -- un reste porte au plus deux sommets
  have hle2 : ∀ r, (Fib N S r).card ≤ 2 := by
    intro r
    by_contra hcon
    obtain ⟨a, ha, b, hb, d, hd, hab, had, hbd⟩ := Finset.two_lt_card.mp (Nat.lt_of_not_le hcon)
    obtain ⟨haS, har⟩ := Finset.mem_filter.mp ha
    obtain ⟨hbS, hbr⟩ := Finset.mem_filter.mp hb
    obtain ⟨hdS, hdr⟩ := Finset.mem_filter.mp hd
    have e1 := cl34eq (hsame a haS b hbS hab (har.trans hbr.symm))
    have e2 := cl34eq (hsame a haS d hdS had (har.trans hdr.symm))
    have e3 := cl34eq (hsame b hbS d hdS hbd (hbr.trans hdr.symm))
    unfold dcl at e1 e2 e3; cls a, b, d; omega
  have hcard : S.card = ∑ r ∈ R, (Fib N S r).card :=
    Finset.card_eq_sum_card_fiberwise (fun x hx => Finset.mem_image_of_mem _ hx)
  have hpt : ∀ r ∈ R, (Fib N S r).card ≤ 1 + (if 2 ≤ (Fib N S r).card then 1 else 0) := by
    intro r _
    have := hle2 r
    split_ifs <;> omega
  have hsum : S.card ≤ R.card + (R.filter (fun r => 2 ≤ (Fib N S r).card)).card := by
    calc S.card = ∑ r ∈ R, (Fib N S r).card := hcard
      _ ≤ ∑ r ∈ R, (1 + (if 2 ≤ (Fib N S r).card then 1 else 0)) := Finset.sum_le_sum hpt
      _ = _ := by rw [Finset.sum_add_distrib, Finset.card_filter]; simp
  by_cases hD : (R.filter (fun r => 2 ≤ (Fib N S r).card)).card ≤ 1
  · have : S.card ≤ w + 1 := by omega
    exact le_trans this (le_max_left _ _)
  · -- deux restes portent deux sommets : il n'y a alors aucun autre reste, et |S| ≤ 4
    obtain ⟨r1, hr1, r2, hr2, hne⟩ := Finset.one_lt_card.mp (Nat.lt_of_not_le hD)
    obtain ⟨_, hd1⟩ := Finset.mem_filter.mp hr1
    obtain ⟨_, hd2⟩ := Finset.mem_filter.mp hr2
    obtain ⟨a1, ha1, b1, hb1, hab1⟩ := Finset.one_lt_card.mp (Nat.lt_of_lt_of_le (Nat.lt_succ_self 1) hd1)
    obtain ⟨a2, ha2, b2, hb2, hab2⟩ := Finset.one_lt_card.mp (Nat.lt_of_lt_of_le (Nat.lt_succ_self 1) hd2)
    obtain ⟨ha1S, ha1r⟩ := Finset.mem_filter.mp ha1
    obtain ⟨hb1S, hb1r⟩ := Finset.mem_filter.mp hb1
    obtain ⟨ha2S, ha2r⟩ := Finset.mem_filter.mp ha2
    obtain ⟨hb2S, hb2r⟩ := Finset.mem_filter.mp hb2
    have s1 := cl34eq (hsame a1 ha1S b1 hb1S hab1 (ha1r.trans hb1r.symm))
    have s2 := cl34eq (hsame a2 ha2S b2 hb2S hab2 (ha2r.trans hb2r.symm))
    have c1 := cl34 (hdiff a1 ha1S a2 ha2S (by rw [ha1r, ha2r]; exact hne)).1
    have c2 := cl34 (hdiff a1 ha1S b2 hb2S (by rw [ha1r, hb2r]; exact hne)).1
    have c3 := cl34 (hdiff b1 hb1S a2 ha2S (by rw [hb1r, ha2r]; exact hne)).1
    have c4 := cl34 (hdiff b1 hb1S b2 hb2S (by rw [hb1r, hb2r]; exact hne)).1
    have hsub : S ⊆ Fib N S r1 ∪ Fib N S r2 := by
      intro z hz
      rw [Finset.mem_union]
      by_contra hcon
      rw [not_or] at hcon
      obtain ⟨hz1, hz2⟩ := hcon
      have hz1' : z % N ≠ r1 := fun h => hz1 (Finset.mem_filter.mpr ⟨hz, h⟩)
      have hz2' : z % N ≠ r2 := fun h => hz2 (Finset.mem_filter.mpr ⟨hz, h⟩)
      have m1 := cl34 (hdiff z hz a1 ha1S (by rw [ha1r]; exact hz1')).1
      have m2 := cl34 (hdiff z hz b1 hb1S (by rw [hb1r]; exact hz1')).1
      have m3 := cl34 (hdiff z hz a2 ha2S (by rw [ha2r]; exact hz2')).1
      have m4 := cl34 (hdiff z hz b2 hb2S (by rw [hb2r]; exact hz2')).1
      unfold dcl at s1 s2 c1 c2 c3 c4 m1 m2 m3 m4
      exact cinq_classes ⟨a1 % 7, Nat.mod_lt _ (by norm_num)⟩ ⟨b1 % 7, Nat.mod_lt _ (by norm_num)⟩
        ⟨a2 % 7, Nat.mod_lt _ (by norm_num)⟩ ⟨b2 % 7, Nat.mod_lt _ (by norm_num)⟩ ⟨z % 7, Nat.mod_lt _ (by norm_num)⟩
        ⟨s1, s2, c1, c2, c3, c4, m1, m2, m3, m4⟩
    have h4 : S.card ≤ 4 := by
      calc S.card ≤ (Fib N S r1 ∪ Fib N S r2).card := Finset.card_le_card hsub
        _ ≤ (Fib N S r1).card + (Fib N S r2).card := Finset.card_union_le _ _
        _ ≤ 2 + 2 := Nat.add_le_add (hle2 r1) (hle2 r2)
    exact le_trans h4 (le_max_right _ _)

-- ====================================================================================== la couleur Q
/-- Dans une clique de la couleur Q, deux sommets différents de même reste ont des classes écartées de 1 ou 2. -/
lemma Q_meme_reste (hQ0 : ∀ D, 0 < D → D < 7 * N → col D = c → D % N = 0 →
      D % 7 = 1 ∨ D % 7 = 2 ∨ D % 7 = 5 ∨ D % 7 = 6)
    (S : Finset ℕ) (hS : CliqueG N c col S) {x y : ℕ} (hx : x ∈ S) (hy : y ∈ S) (hxy : x ≠ y)
    (hr : x % N = y % N) : ecart x y % 7 ≠ 0 ∧ ecart x y % 7 ≠ 3 ∧ ecart x y % 7 ≠ 4 := by
  obtain ⟨h0, hpos, hlt, hcol⟩ := ecart_mod_zero N c col S hS hx hy hxy hr
  have := hQ0 _ hpos hlt hcol h0
  omega

/-- Un reste porte au plus trois sommets d'une clique de la couleur Q. -/
lemma Q_fib_le3 (hQ0 : ∀ D, 0 < D → D < 7 * N → col D = c → D % N = 0 →
      D % 7 = 1 ∨ D % 7 = 2 ∨ D % 7 = 5 ∨ D % 7 = 6)
    (S : Finset ℕ) (hS : CliqueG N c col S) (r : ℕ) : (Fib N S r).card ≤ 3 := by
  by_contra hcon
  have h3 : 3 < (Fib N S r).card := Nat.lt_of_not_le hcon
  obtain ⟨a, ha, b, hb, d, hd, hab, had, hbd⟩ := Finset.two_lt_card.mp (by omega : 2 < (Fib N S r).card)
  have h3' : 2 < ((Fib N S r).erase a).card := by rw [Finset.card_erase_of_mem ha]; omega
  obtain ⟨p, hp, q, hq, s, hs, hpq, hps, hqs⟩ := Finset.two_lt_card.mp h3'
  obtain ⟨hpa, hpF⟩ := Finset.mem_erase.mp hp
  obtain ⟨hqa, hqF⟩ := Finset.mem_erase.mp hq
  obtain ⟨hsa, hsF⟩ := Finset.mem_erase.mp hs
  obtain ⟨haS, har⟩ := Finset.mem_filter.mp ha
  obtain ⟨hpS, hpr⟩ := Finset.mem_filter.mp hpF
  obtain ⟨hqS, hqr⟩ := Finset.mem_filter.mp hqF
  obtain ⟨hsS, hsr⟩ := Finset.mem_filter.mp hsF
  have e1 := cl034 (Q_meme_reste N c col hQ0 S hS haS hpS (Ne.symm hpa) (har.trans hpr.symm))
  have e2 := cl034 (Q_meme_reste N c col hQ0 S hS haS hqS (Ne.symm hqa) (har.trans hqr.symm))
  have e3 := cl034 (Q_meme_reste N c col hQ0 S hS haS hsS (Ne.symm hsa) (har.trans hsr.symm))
  have e4 := cl034 (Q_meme_reste N c col hQ0 S hS hpS hqS hpq (hpr.trans hqr.symm))
  have e5 := cl034 (Q_meme_reste N c col hQ0 S hS hpS hsS hps (hpr.trans hsr.symm))
  have e6 := cl034 (Q_meme_reste N c col hQ0 S hS hqS hsS hqs (hqr.trans hsr.symm))
  unfold dcl at e1 e2 e3 e4 e5 e6; cls a, p, q, s; omega

/-- Le motif « deux classes consécutives x, x + 1 et rien d'autre », dont la classe x + 4 tombe dans la fenêtre
{b, b + 1, b + 2}. -/
def Motif (S : Finset ℕ) (r b : ℕ) : Prop :=
  ∃ x ∈ Fib N S r, ∃ y ∈ Fib N S r, y % 7 = (x % 7 + 1) % 7 ∧
    (∀ z ∈ Fib N S r, z % 7 = x % 7 ∨ z % 7 = y % 7) ∧ (x % 7 + 4 + 7 - b) % 7 < 3

/-- Le reste r appartient à la clique K_b : reste simple dont la classe est dans la fenêtre {b, b + 1, b + 2},
ou reste multiple sans le motif interdit. -/
def Pb (S : Finset ℕ) (b r : ℕ) : Prop :=
  ((Fib N S r).card = 1 ∧ ∃ x ∈ Fib N S r, (x % 7 + 7 - b) % 7 < 3) ∨
  (2 ≤ (Fib N S r).card ∧ ¬ Motif N S r b)

/-- Deux restes multiples sont toujours reliés dans H. -/
lemma Q_adj_multiples (hN : 0 < N)
    (hQ0 : ∀ D, 0 < D → D < 7 * N → col D = c → D % N = 0 →
      D % 7 = 1 ∨ D % 7 = 2 ∨ D % 7 = 5 ∨ D % 7 = 6)
    (S : Finset ℕ) (hS : CliqueG N c col S) {r r' : ℕ} (hne : r ≠ r')
    (hr : 2 ≤ (Fib N S r).card) (hr' : 2 ≤ (Fib N S r').card) : AdjH N c col r r' := by
  obtain ⟨y1, hy1, y2, hy2, hy12⟩ := Finset.one_lt_card.mp (Nat.lt_of_lt_of_le (Nat.lt_succ_self 1) hr)
  obtain ⟨z1, hz1, z2, hz2, hz12⟩ := Finset.one_lt_card.mp (Nat.lt_of_lt_of_le (Nat.lt_succ_self 1) hr')
  obtain ⟨hy1S, hy1r⟩ := Finset.mem_filter.mp hy1
  obtain ⟨hy2S, hy2r⟩ := Finset.mem_filter.mp hy2
  obtain ⟨hz1S, hz1r⟩ := Finset.mem_filter.mp hz1
  obtain ⟨hz2S, hz2r⟩ := Finset.mem_filter.mp hz2
  have ey := cl034 (Q_meme_reste N c col hQ0 S hS hy1S hy2S hy12 (hy1r.trans hy2r.symm))
  have ez := cl034 (Q_meme_reste N c col hQ0 S hS hz1S hz2S hz12 (hz1r.trans hz2r.symm))
  have d11 : y1 % N ≠ z1 % N := by rw [hy1r, hz1r]; exact hne
  have d12 : y1 % N ≠ z2 % N := by rw [hy1r, hz2r]; exact hne
  have d21 : y2 % N ≠ z1 % N := by rw [hy2r, hz1r]; exact hne
  have d22 : y2 % N ≠ z2 % N := by rw [hy2r, hz2r]; exact hne
  by_cases c11 : ecart y1 z1 % 7 ≠ 3 ∧ ecart y1 z1 % 7 ≠ 4
  · have := adj_of_pair N c col hN S hS hy1S hz1S d11 c11.1 c11.2; rwa [hy1r, hz1r] at this
  by_cases c12 : ecart y1 z2 % 7 ≠ 3 ∧ ecart y1 z2 % 7 ≠ 4
  · have := adj_of_pair N c col hN S hS hy1S hz2S d12 c12.1 c12.2; rwa [hy1r, hz2r] at this
  by_cases c21 : ecart y2 z1 % 7 ≠ 3 ∧ ecart y2 z1 % 7 ≠ 4
  · have := adj_of_pair N c col hN S hS hy2S hz1S d21 c21.1 c21.2; rwa [hy2r, hz1r] at this
  by_cases c22 : ecart y2 z2 % 7 ≠ 3 ∧ ecart y2 z2 % 7 ≠ 4
  · have := adj_of_pair N c col hN S hS hy2S hz2S d22 c22.1 c22.2; rwa [hy2r, hz2r] at this
  exfalso
  have k11 : dcl y1 z1 = 3 ∨ dcl y1 z1 = 4 := by unfold ecart at c11; unfold dcl; omega
  have k12 : dcl y1 z2 = 3 ∨ dcl y1 z2 = 4 := by unfold ecart at c12; unfold dcl; omega
  have k21 : dcl y2 z1 = 3 ∨ dcl y2 z1 = 4 := by unfold ecart at c21; unfold dcl; omega
  have k22 : dcl y2 z2 = 3 ∨ dcl y2 z2 = 4 := by unfold ecart at c22; unfold dcl; omega
  unfold dcl at ey ez k11 k12 k21 k22; cls y1, y2, z1, z2; omega

/-- Un reste simple de K_b et un reste multiple de K_b sont reliés dans H. -/
lemma Q_adj_simple_multiple (hN : 0 < N)
    (hQ0 : ∀ D, 0 < D → D < 7 * N → col D = c → D % N = 0 →
      D % 7 = 1 ∨ D % 7 = 2 ∨ D % 7 = 5 ∨ D % 7 = 6)
    (S : Finset ℕ) (hS : CliqueG N c col S) {b r r' : ℕ} (hb : b < 7) (hne : r ≠ r')
    {x : ℕ} (hx : x ∈ Fib N S r) (hxb : (x % 7 + 7 - b) % 7 < 3)
    (hr' : 2 ≤ (Fib N S r').card) (hm : ¬ Motif N S r' b) : AdjH N c col r r' := by
  obtain ⟨hxS, hxr⟩ := Finset.mem_filter.mp hx
  by_cases hex : ∃ z ∈ Fib N S r', dcl x z ≠ 3 ∧ dcl x z ≠ 4
  · obtain ⟨z, hz, h34⟩ := hex
    obtain ⟨hzS, hzr⟩ := Finset.mem_filter.mp hz
    have d : x % N ≠ z % N := by rw [hxr, hzr]; exact hne
    have e := cl34' h34
    have := adj_of_pair N c col hN S hS hxS hzS d e.1 e.2; rwa [hxr, hzr] at this
  · exfalso
    -- tous les sommets de reste r' ont une classe écartée de 3 ou 4 de celle de x
    have k : ∀ z ∈ Fib N S r', dcl x z = 3 ∨ dcl x z = 4 := by
      intro z hz
      by_contra hc
      exact hex ⟨z, hz, by unfold dcl at hc ⊢; omega⟩
    obtain ⟨z1, hz1, z2, hz2, hz12⟩ := Finset.one_lt_card.mp (Nat.lt_of_lt_of_le (Nat.lt_succ_self 1) hr')
    obtain ⟨hz1S, hz1r⟩ := Finset.mem_filter.mp hz1
    obtain ⟨hz2S, hz2r⟩ := Finset.mem_filter.mp hz2
    have e12 := cl034 (Q_meme_reste N c col hQ0 S hS hz1S hz2S hz12 (hz1r.trans hz2r.symm))
    have k1 := k z1 hz1
    have k2 := k z2 hz2
    apply hm
    -- l'un des deux a la classe x + 3, l'autre la classe x + 4
    by_cases hc : dcl x z1 = 4
    · refine ⟨z1, hz1, z2, hz2, ?_, ?_, ?_⟩
      · unfold dcl at e12 k1 k2 hc; cls x, z1, z2; omega
      · intro z hz
        have kz := k z hz
        unfold dcl at kz k1 k2 e12 hc; cls x, z1, z2, z; omega
      · unfold dcl at hc; cls x, z1; omega
    · refine ⟨z2, hz2, z1, hz1, ?_, ?_, ?_⟩
      · unfold dcl at e12 k1 k2 hc; cls x, z1, z2; omega
      · intro z hz
        have kz := k z hz
        unfold dcl at kz k1 k2 e12 hc; cls x, z1, z2, z; omega
      · unfold dcl at hc k1 k2 e12; cls x, z1, z2; omega

open Classical in
/-- K_b est une clique de H. -/
lemma Q_clique_Kb (hN : 0 < N)
    (hQ0 : ∀ D, 0 < D → D < 7 * N → col D = c → D % N = 0 →
      D % 7 = 1 ∨ D % 7 = 2 ∨ D % 7 = 5 ∨ D % 7 = 6)
    (S : Finset ℕ) (hS : CliqueG N c col S) (b : ℕ) (hb : b < 7) :
    CliqueH N c col ((S.image (fun x => x % N)).filter (Pb N S b)) := by
  classical
  constructor
  · intro r hr
    exact restes_lt N hN S r (Finset.mem_filter.mp hr).1
  · intro r hr r' hr' hne
    obtain ⟨_, hP⟩ := Finset.mem_filter.mp hr
    obtain ⟨_, hP'⟩ := Finset.mem_filter.mp hr'
    rcases hP with ⟨_, x, hx, hxb⟩ | ⟨hmul, hm⟩
    · rcases hP' with ⟨_, x', hx', hxb'⟩ | ⟨hmul', hm'⟩
      · obtain ⟨hxS, hxr⟩ := Finset.mem_filter.mp hx
        obtain ⟨hxS', hxr'⟩ := Finset.mem_filter.mp hx'
        have d : x % N ≠ x' % N := by rw [hxr, hxr']; exact hne
        have h34 : ecart x x' % 7 ≠ 3 ∧ ecart x x' % 7 ≠ 4 := cl34' (by unfold dcl; cls x, x'; omega)
        have := adj_of_pair N c col hN S hS hxS hxS' d h34.1 h34.2; rwa [hxr, hxr'] at this
      · exact Q_adj_simple_multiple N c col hN hQ0 S hS hb hne hx hxb hmul' hm'
    · rcases hP' with ⟨_, x', hx', hxb'⟩ | ⟨hmul', hm'⟩
      · exact adjH_symm N c col (Q_adj_simple_multiple N c col hN hQ0 S hS hb (Ne.symm hne) hx' hxb' hmul hm)
      · exact Q_adj_multiples N c col hN hQ0 S hS hne hmul hmul'

open Classical in
/-- Les restes multiples forment une clique de H. -/
lemma Q_clique_K7 (hN : 0 < N)
    (hQ0 : ∀ D, 0 < D → D < 7 * N → col D = c → D % N = 0 →
      D % 7 = 1 ∨ D % 7 = 2 ∨ D % 7 = 5 ∨ D % 7 = 6)
    (S : Finset ℕ) (hS : CliqueG N c col S) :
    CliqueH N c col ((S.image (fun x => x % N)).filter (fun r => 2 ≤ (Fib N S r).card)) := by
  classical
  constructor
  · intro r hr
    exact restes_lt N hN S r (Finset.mem_filter.mp hr).1
  · intro r hr r' hr' hne
    exact Q_adj_multiples N c col hN hQ0 S hS hne (Finset.mem_filter.mp hr).2 (Finset.mem_filter.mp hr').2

/-- Nombre de fenêtres {b, b+1, b+2} (b < 7) qui contiennent une classe donnée : 3. -/
lemma fenetres_simple (s : ℕ) (hs : s < 7) :
    (∑ b ∈ Finset.range 7, if (s + 7 - b) % 7 < 3 then 1 else 0) = 3 := by
  interval_cases s <;> first | decide | norm_num [Finset.sum_range_succ]

/-- Nombre de fenêtres qui ne contiennent pas une classe donnée : 4. -/
lemma fenetres_double (s : ℕ) (hs : s < 7) :
    (∑ b ∈ Finset.range 7, if (s + 4 + 7 - b) % 7 < 3 then 0 else 1) = 4 := by
  interval_cases s <;> first | decide | norm_num [Finset.sum_range_succ]

open Classical in
/-- Le comptage : chaque reste r de la clique est compté au moins 3 |Fib r| fois dans les cliques K_0, …, K_6,
K_7, K_7. -/
lemma Q_compte (h7 : Nat.Coprime 7 N)
    (hQ0 : ∀ D, 0 < D → D < 7 * N → col D = c → D % N = 0 →
      D % 7 = 1 ∨ D % 7 = 2 ∨ D % 7 = 5 ∨ D % 7 = 6)
    (S : Finset ℕ) (hS : CliqueG N c col S) (r : ℕ) (hr : r ∈ S.image (fun x => x % N)) :
    3 * (Fib N S r).card ≤
      (∑ b ∈ Finset.range 7, if Pb N S b r then 1 else 0) + 2 * (if 2 ≤ (Fib N S r).card then 1 else 0) := by
  classical
  have hne : (Fib N S r).Nonempty := by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hr
    exact ⟨x, Finset.mem_filter.mpr ⟨hx, rfl⟩⟩
  have hpos : 1 ≤ (Fib N S r).card := Finset.card_pos.mpr hne
  by_cases h1 : (Fib N S r).card = 1
  · -- reste simple
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp h1
    have hxF : x ∈ Fib N S r := by rw [hx]; exact Finset.mem_singleton_self x
    have hsum : (∑ b ∈ Finset.range 7, if Pb N S b r then 1 else 0) =
        ∑ b ∈ Finset.range 7, if (x % 7 + 7 - b) % 7 < 3 then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro b _
      have hiff : Pb N S b r ↔ (x % 7 + 7 - b) % 7 < 3 := by
        constructor
        · intro hP
          rcases hP with ⟨_, y, hy, hyb⟩ | ⟨h2, _⟩
          · rw [hx] at hy; rw [Finset.mem_singleton.mp hy] at hyb; exact hyb
          · omega
        · intro hb
          exact Or.inl ⟨h1, x, hxF, hb⟩
      exact if_congr hiff rfl rfl
    rw [hsum, fenetres_simple (x % 7) (Nat.mod_lt _ (by norm_num)), h1]
    split_ifs <;> omega
  · have h2 : 2 ≤ (Fib N S r).card := by omega
    rw [if_pos h2]
    have hle3 := Q_fib_le3 N c col hQ0 S hS r
    -- le motif sans condition de fenêtre
    by_cases hmot : ∃ x ∈ Fib N S r, ∃ y ∈ Fib N S r, y % 7 = (x % 7 + 1) % 7 ∧
        ∀ z ∈ Fib N S r, z % 7 = x % 7 ∨ z % 7 = y % 7
    · obtain ⟨x, hx, y, hy, hyx, hall⟩ := hmot
      -- alors le reste porte exactement deux sommets
      have hinj : Set.InjOn (fun z => z % 7) ((Fib N S r : Finset ℕ) : Set ℕ) := by
        intro a ha b hb hab
        by_contra hne
        exact classes_distinctes N c col h7 S hS ha hb hne hab
      have himg : (Fib N S r).image (fun z => z % 7) ⊆ {x % 7, y % 7} := by
        intro k hk
        obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hk
        rcases hall z hz with h | h <;> simp [h]
      have hc2 : (Fib N S r).card ≤ 2 := by
        rw [← Finset.card_image_of_injOn hinj]
        exact le_trans (Finset.card_le_card himg) Finset.card_le_two
      -- pour toute fenêtre qui ne contient pas x + 4, le reste est dans K_b
      have hpt : ∀ b ∈ Finset.range 7,
          (if (x % 7 + 4 + 7 - b) % 7 < 3 then 0 else 1) ≤ (if Pb N S b r then 1 else 0) := by
        intro b _
        by_cases hw : (x % 7 + 4 + 7 - b) % 7 < 3
        · rw [if_pos hw]; exact Nat.zero_le _
        · have hP : Pb N S b r := by
            refine Or.inr ⟨h2, ?_⟩
            intro hM
            obtain ⟨x', hx', y', hy', hyx', hall', hb'⟩ := hM
            -- x' a la classe de x (sinon celle de y, et alors y' aurait une classe impossible)
            rcases hall x' hx' with hx'c | hx'c
            · exact hw (by omega)
            · rcases hall y' hy' with hy'c | hy'c <;> omega
          rw [if_neg hw, if_pos hP]
      have := Finset.sum_le_sum hpt
      rw [fenetres_double (x % 7) (Nat.mod_lt _ (by norm_num))] at this
      omega
    · -- pas de motif : le reste est dans toutes les cliques K_b
      have hall : ∀ b ∈ Finset.range 7, (if Pb N S b r then 1 else 0) = 1 := by
        intro b _
        rw [if_pos]
        refine Or.inr ⟨h2, ?_⟩
        intro hM
        obtain ⟨x, hx, y, hy, hyx, hz, _⟩ := hM
        exact hmot ⟨x, hx, y, hy, hyx, hz⟩
      rw [Finset.sum_congr rfl hall]
      simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
      omega

open Classical in
/-- **Couleur Q.** Si les longueurs de couleur c de reste nul ont toutes la classe 1, 2, 5 ou 6, et si toute clique
de H a au plus w sommets, alors toute clique de la couleur c a au plus 3w sommets. -/
theorem fait_Q (hN : 0 < N) (h7 : Nat.Coprime 7 N)
    (hQ0 : ∀ D, 0 < D → D < 7 * N → col D = c → D % N = 0 →
      D % 7 = 1 ∨ D % 7 = 2 ∨ D % 7 = 5 ∨ D % 7 = 6)
    (w : ℕ) (hH : ∀ T : Finset ℕ, CliqueH N c col T → T.card ≤ w)
    (S : Finset ℕ) (hS : CliqueG N c col S) : S.card ≤ 3 * w := by
  classical
  set R := S.image (fun x => x % N) with hR
  have hcard : S.card = ∑ r ∈ R, (Fib N S r).card :=
    Finset.card_eq_sum_card_fiberwise (fun x hx => Finset.mem_image_of_mem _ hx)
  have hpt : ∀ r ∈ R, 3 * (Fib N S r).card ≤
      (∑ b ∈ Finset.range 7, if Pb N S b r then 1 else 0) + 2 * (if 2 ≤ (Fib N S r).card then 1 else 0) :=
    fun r hr => Q_compte N c col h7 hQ0 S hS r hr
  have h1 : ∀ b ∈ Finset.range 7, (R.filter (Pb N S b)).card ≤ w :=
    fun b hb => hH _ (Q_clique_Kb N c col hN hQ0 S hS b (Finset.mem_range.mp hb))
  have h2 : (R.filter (fun r => 2 ≤ (Fib N S r).card)).card ≤ w := hH _ (Q_clique_K7 N c col hN hQ0 S hS)
  have hmain : 3 * S.card ≤ 7 * w + 2 * w := by
    calc 3 * S.card = ∑ r ∈ R, 3 * (Fib N S r).card := by rw [hcard, Finset.mul_sum]
      _ ≤ ∑ r ∈ R, ((∑ b ∈ Finset.range 7, if Pb N S b r then 1 else 0) +
            2 * (if 2 ≤ (Fib N S r).card then 1 else 0)) := Finset.sum_le_sum hpt
      _ = (∑ b ∈ Finset.range 7, (R.filter (Pb N S b)).card) +
            2 * (R.filter (fun r => 2 ≤ (Fib N S r).card)).card := by
          rw [Finset.sum_add_distrib, Finset.sum_comm, ← Finset.mul_sum]
          simp only [Finset.card_filter]
      _ ≤ (∑ b ∈ Finset.range 7, w) + 2 * w :=
          Nat.add_le_add (Finset.sum_le_sum h1) (Nat.mul_le_mul_left 2 h2)
      _ = 7 * w + 2 * w := by simp only [Finset.sum_const, Finset.card_range, smul_eq_mul]
  omega

end Septuplement

#print axioms Septuplement.fait_autre
#print axioms Septuplement.fait_P
#print axioms Septuplement.fait_Q
