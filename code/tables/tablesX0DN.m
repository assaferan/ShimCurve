// CMFLoad below requires downloading the appropriate cmf data (cmfdata.txt)

intrinsic X0DNBaseGenus(D::RngIntElt, N::RngIntElt, g::RngIntElt, W::SeqEnum[RngIntElt]) -> RngIntElt
    {The genus h of the quotient of the upper half plane by Gamma = O^1 <w_m : m in W>, for O an Eichler order of level N >= 1 (N need not be squarefree) in the quaternion algebra of discriminant D > 1, coprime to N, X_0(D;N) of genus g, and W a subgroup of the Atkin-Lehner group, given as the list of all its elements (Hall divisors m of D*N, 1 included). g is a cross-check: it is refused unless it is the genus of X_0(D;N) from Ogg's formula, SignatureX0DN(D, N)[1]. This is the h of NormalizerPlusData(O, mu) for W = AutMuALSubgroup(O, mu), computed by Riemann-Hurwitz from Ogg's fixed point counts instead of a fundamental domain.}
    // D must be a discriminant: SignatureX0DN has no cusp term, so D = 1
    // (X_0(N)) would give a wrong h.
    error if not (D gt 1 and MoebiusMu(D) eq 1 and N ge 1 and GCD(D, N) eq 1),
        Sprintf("X0DNBaseGenus: D = %o, N = %o is not a quaternion discriminant D > 1 and a level N >= 1 coprime to it", D, N);
    // W is used as a group below (#W, one w_m per element): refuse a list
    // that is not one, and a g that is not Ogg's genus of X_0(D;N).
    DN := D*N;
    error if not (1 in W and #Set(W) eq #W
                  and forall{m : m in W | m gt 0 and DN mod m eq 0 and GCD(m, DN div m) eq 1}
                  and forall{<m, n> : m, n in W | (m*n div GCD(m, n)^2) in W}),
        Sprintf("X0DNBaseGenus: W = %o is not a subgroup of the Atkin-Lehner group of X_0(%o;%o)", W, D, N);
    gOgg := SignatureX0DN(D, N)[1];
    error if g ne gOgg,
        Sprintf("X0DNBaseGenus: g = %o is not the genus %o of X_0(%o;%o)", g, gOgg, D, N);
    // 2g-2 = #W*(2h-2) + sum_m F_m, F_m the fixed points of w_m: a point
    // stabilizer is cyclic, so it is <w_m> for one m. The quotient by <w_m>
    // has genus (2g+2-F_m)/4 (SignatureX0DNmodAtkinLehnerElement).
    F := [2*g + 2 - 4*SignatureX0DNmodAtkinLehnerElement(D, N, m)[1] : m in W | m ne 1];
    h := 1 + (2*g - 2 - &+([0] cat F)) / (2*#W);
    error if not (IsIntegral(h) and 0 le h and h le g),
        Sprintf("X0DNBaseGenus: genus %o of X_0(%o;%o)/W, W = %o, is not in 0..%o", h, D, N, W, g);
    return Integers()!h;
end intrinsic;

intrinsic X0DNdata(DBound::RngIntElt, NBound::RngIntElt : verbose:=true, DNBound:=DBound) -> Any
    {Outputs data table for the shimura curves X0(D;N), where D a quaternion discriminant and N squarefree and coprime to D, with D <= DBound, 1 <= N <= NBound and D*N <= DNBound; N = 1 gives the maximal orders, so NBound = 1 gives exactly those. One row per class of polarized orders (O, +-mu) of degree 1, labelled by its mu_label discB.discO.1.k; an order with no such class gets no row. Needs ./code/jacobian_decomp/cmfdata.txt (see make_cmfdata.py there).}

    error if NBound lt 1, "X0DNdata: NBound must be at least 1";
    filename := Sprintf("./data/genera-tables/SignatureTableX0DN_%o_%o.txt", DBound, NBound);
    header := "label|Glabel|all_degree1_points_known|autmuO_norms|bad_primes|base_genus|base_gerbiness|cm_discriminants|coarse_class|coarse_class_num|coarse_index|coarse_label|coarse_num|conductor|curve_label|deg_mu|dims|discB|discO|fine_label|fine_num|fuchsian_index|galEnd|generators|genus|genus_minus_rank|gerbiness|aut_gerbiness|has_obstruction|index|is_coarse|is_split|lattice_labels|lattice_x|level|level_is_squarefree|level_radical|level_is_prime|level_is_prime_power|log_conductor|models|mu_label|mults|name|newforms|nu2|nu3|nu4|nu6|num_bad_primes|num_known_degree1_noncm_points|num_known_degree1_points|obstructions|order_label|parents|parents_conj|pointless|power|psl2label|q_gonality|q_gonality_bounds|qbar_gonality|qbar_gonality_bounds|ram_data_elts|rank|reductions|scalar_label|simple|squarefree|torsion|trace_hash|traces\n";
    mu_label_col := Index(Split(header, "|"), "mu_label");

    // Collect already-computed mu_labels so we can resume without recomputing.
    done_keys := {};
    file_exists := false;
    try
        f := Open(filename, "r"); delete f;
        file_exists := true;
    catch e
        file_exists := false;
    end try;
    if file_exists then
        // Each row is written with its newline in one call: a last line
        // without one was cut short. Drop it, so that its row is recomputed.
        content := Read(filename);
        if #content gt 0 and content[#content] ne "\n" then
            cut := Split(content, "\n");
            cut := cut[#cut];
            if verbose then printf "Dropping the incomplete last line of %o\n", filename; end if;
            content := Substring(content, 1, #content - #cut);
            f := Open(filename, "w"); delete f;
            fprintf filename, "%o", content;
        end if;
        // An empty file (or only a cut header) is started afresh.
        file_exists := #content gt 0;
    end if;
    if file_exists then
        ncols := #Split(header, "|");
        f := Open(filename, "r");
        line := Gets(f);
        // A file with other columns (e.g. without base_gerbiness) cannot be
        // resumed. error, not require: require names the last intrinsic called.
        if IsEof(line) or line cat "\n" ne header then
            error "X0DNdata: existing " cat filename cat " has a different header; move it aside";
        end if;
        while not IsEof(line) do
            parts := Split(line, "|");
            // Only a row with all its columns is done (Split drops empty fields).
            if #[c : c in Eltseq(line) | c eq "|"] eq ncols - 1 and #parts ge mu_label_col
               and #parts[1] gt 0 and parts[1][1] ge "0" and parts[1][1] le "9" then
                // Older files have mu_labels order_label.deg ("6.5.1"), which
                // are not the class labels discB.discO.1.k: do not mix them.
                if #Split(parts[mu_label_col], ".") ne 4 then
                    error "X0DNdata: existing " cat filename cat " has mu_labels of the old format ("
                          cat parts[mu_label_col] cat "); move it aside";
                end if;
                Include(~done_keys, parts[mu_label_col]);
            end if;
            line := Gets(f);
        end while;
        delete f;
    else
        f := Open(filename, "w"); delete f;
        fprintf filename, header;
        fprintf filename, "text|text|boolean|integer[]|integer[]|integer|integer|integer[]|text|integer|integer|text|integer|integer[]|text|integer|integer[]|integer|integer|text|integer|integer|text|integer[]|integer|integer|integer|integer|smallint|integer|boolean|boolean|text[]|integer[]|integer|boolean|integer|boolean|boolean|numeric|smallint|text|integer[]|text|text[]|integer|integer|integer|integer|integer|integer|integer|integer[]|text|text[]|integer[]|boolean|boolean|text|integer|integer[]|integer|integer[]|numeric[]|integer|text[]|text|boolean|boolean|integer[]|bigint|integer[]\n\n";
    end if;
    // Preload the degree 1 classes of polarized orders from the polarized
    // tables: order_label -> [<mu_label, AutmuO_size, mu in the stored basis>].
    deg1 := AssociativeArray();
    for fname in ["./data/quaternion-orders/quaternion-maximal-orders-polarized.txt",
                  "./data/quaternion-orders/quaternion-Eichler-orders-polarized.txt"] do
        try
            pol_file := Open(fname, "r");
        catch e
            continue;
        end try;
        _ := Gets(pol_file); _ := Gets(pol_file); _ := Gets(pol_file); // header, types, blank
        pol_line := Gets(pol_file);
        while not IsEof(pol_line) do
            fields := Split(pol_line, "|");
            if #fields ge 6 and StringToInteger(fields[4]) eq 1 then
                if not IsDefined(deg1, fields[2]) then deg1[fields[2]] := []; end if;
                Append(~deg1[fields[2]], <fields[1], StringToInteger(fields[6]),
                    eval ReplaceString(ReplaceString(fields[3], "{", "["), "}", "]")>);
            end if;
            pol_line := Gets(pol_file);
        end while;
        delete pol_file;
    end for;

    // Preload order basis data from quaternion-orders.txt (keyed by "D.DN") so that
    // Eichler orders are reconstructed from the stored basis rather than recomputed.
    ord_data := AssociativeArray();
    try
        f := Open("./data/quaternion-orders/quaternion-orders.txt", "r"); delete f;
        f := Open("./data/quaternion-orders/quaternion-orders.txt", "r");
        _ := Gets(f); _ := Gets(f); _ := Gets(f); // header, types, blank
        line := Gets(f);
        while not IsEof(line) do
            if #line gt 0 then
                fields := Split(line, "|");
                if #fields ge 7 and #fields[1] gt 0 and fields[1][1] ge "0" and fields[1][1] le "9" then
                    ord_data[fields[1]] := <fields[2], fields[3], fields[6], fields[7]>;
                end if;
            end if;
            line := Gets(f);
        end while;
        delete f;
    catch e
        ord_data := AssociativeArray();
    end try;

    // we only want D square-free, with an even number of prime factors.
    for D in [D : D in [6..DBound] | MoebiusMu(D) eq 1] do
        // we want N that are coprime to D and square-free.
        for N in [N : N in [1..NBound] | GCD(D,N) eq 1] do
            if (Gcd(D,N) gt 1) or (not IsSquarefree(N)) then continue; end if; // D and N are artificially coprime, local ideal theory is simpler when N is squarefree
            if D*N gt DNBound then continue; end if;
            if verbose then printf "D = %o, N = %o\n", D, N; end if;
            ord_label := N eq 1 select Sprintf("%o", D) else Sprintf("%o.%o", D, D*N);
            if IsDefined(ord_data, ord_label) then
                dat := ord_data[ord_label];
                B := QuaternionAlgebra(Rationals(), StringToInteger(dat[1]), StringToInteger(dat[2]));
                nums   := eval ReplaceString(ReplaceString(dat[3], "{", "["), "}", "]");
                denoms := eval ReplaceString(ReplaceString(dat[4], "{", "["), "}", "]");
                gens_rat := [&+[nums[k][c]*Basis(B)[c] : c in [1..4]] / denoms[k] : k in [1..4]];
                O := QuaternionOrder(gens_rat);
                if verbose then printf "found basis of O\n"; end if;
            else
                // Without the stored basis the mu of the polarized tables cannot
                // be read, and a fresh order need not have the stored labels.
                error Sprintf("X0DNdata: order %o is not in ./data/quaternion-orders/quaternion-orders.txt", ord_label);
            end if;
            // One curve per degree 1 class of polarized orders (O, +-mu): <mu_label,
            // #Aut_(+-mu)(O), mu>, from the polarized tables (mu in the stored basis).
            if IsDefined(deg1, ord_label) then
                classes := [<c[1], c[2], &+[c[3][k]*gens_rat[k] : k in [1..4]]> : c in deg1[ord_label]];
            else
                classes := [<LMFDBLabel(O, c`mu), c`aut_size, c`mu> : c in PolarizedOrderClasses(O, 1)];
            end if;
            assert forall{c : c in classes | c[3]^2 eq -D*N};
            if #classes eq 0 and verbose then
                printf "No polarized order of degree 1 on %o: no row\n", ord_label;
            end if;
            classes := [c : c in classes | c[1] notin done_keys];
            if #classes eq 0 then continue; end if;
            X := CMFLoad(D, N : cmfdatafile := "./code/jacobian_decomp/cmfdata.txt", levelbound:=D*N);
            Gamma := FuchsianGroup(O : VerifyEichler := false);
            // e := EllipticInvariants(Gamma);
            Glabel:="1.1";
            all_degree1_points_known:="\\N";
            autmuO_norms:="\\N";
            bad_primes := "{" cat Join([Sprintf("%o", p) : p in PrimeDivisors(D*N)], ",") cat "}";
            cm_discriminants:="\\N";
            coarse_class:="a";
            coarse_class_num:="1";
            genus:=Genus(Gamma);
            newforms, mults, dims, conductor, rank, simple := JLDecomposition(D, N, X : g := genus);
            squarefree := &and[m eq 1 : m in mults] select "T" else "F";
            newforms := #newforms eq 0 select "{}" else "{" cat Join(newforms, ",") cat "}";
            mults := #mults eq 0 select "{}" else "{" cat Join([Sprintf("%o", m) : m in mults], ",") cat "}";
            dims := #dims eq 0 select "{}" else "{" cat Join([Sprintf("%o", d) : d in dims], ",") cat "}";
            conductor := #conductor eq 0 select "{}" else "{" cat Join(["{" cat Sprintf("%o", fac[1]) cat "," cat Sprintf("%o", fac[2]) cat "}" : fac in conductor], ",") cat "}";
            for cl in classes do
                mu_label, size_AutmuO, mu := Explode(cl);
                base_genus := X0DNBaseGenus(D, N, genus, AutMuALSubgroup(O, mu));
                coarse_index:=size_AutmuO;
                coarse_label:=Sprintf("1.%o.%o.%o.1", size_AutmuO, genus, coarse_class);
                coarse_num:=1;
                curve_label:="\\N";
                deg_mu:=1;
                discB:=D;
                discO:=D*N;
                fine_label:=coarse_label;
                fine_num:="\\N";
                fuchsian_index:=size_AutmuO; // Double check that this is the correct index
                galEnd:="\\N";
                generators:="\\N";
                genus_minus_rank:=genus - rank;
                // gerbiness = #ker(f: Aut_(+-mu)(O) -> Aut(X)) = #(O meet Q(mu))^x/<-1>.
                gerbiness := AutGerbiness(O, mu);
                // K is an extension of ker(f) by K meet O^x = <-1>, so #K = 2 * gerbiness.
                base_gerbiness := 2 * gerbiness;
                // Equal to gerbiness (asserted in enumerate-H.m). Both are 1 here: S^x
                // is larger than {+-1} only if D*N is 1 or 3, and D*N >= 6.
                aut_gerbiness := gerbiness;
                has_obstruction:="\\N";
                index:=size_AutmuO;
                is_coarse:="F";
                is_split:="\\N";
                lattice_labels:="\\N";
                lattice_x:="\\N";
                level:=N;
                level_is_squarefree:=IsSquarefree(N) select "T" else "F";
                level_radical:=&*[Integers() | p : p in PrimeDivisors(N)]; // 1 for N = 1
                level_is_prime := IsPrime(N) select "T" else "F";
                level_is_prime_power := (N gt 1 and IsPrimePower(N)) select "T" else "F";
                log_conductor:="\\N";
                models:="\\N";
                name:=N eq 1 select Sprintf("X(%o;1)",D) else "X(" cat Sprintf("%o,%o;1)", D,N);
                nu2:=0; nu3:=0; nu4:=0; nu6:=0;
                for pair in EllipticInvariants(Gamma) do
                    if pair[1] eq 2 then nu2 := pair[2];
                    elif pair[1] eq 3 then nu3 := pair[2];
                    elif pair[1] eq 4 then nu4 := pair[2];
                    elif pair[1] eq 6 then nu6 := pair[2];
                    end if;
                end for;
                num_bad_primes:=#PrimeDivisors(D*N);
                num_known_degree1_noncm_points:="\\N";
                num_known_degree1_points:="\\N";
                obstructions:="\\N";
                if N eq 1 then
                    order_label:=Sprintf("%o",D);
                else
                    order_label:=Sprintf("%o.%o",D,D*N);
                end if;
                label:=mu_label cat "." cat coarse_label;
                parents:="\\N";
                parents_conj:="\\N";
                pointless:="\\N";
                power:="\\N";
                psl2label:=label;
                gonality_temp:=GonalityBoundListX0DN(D,N);
                q_gonality:=gonality_temp[1];
                q_gonality_bounds:=Sprintf("{%o,%o}",gonality_temp[2][1],gonality_temp[2][2]);
                qbar_gonality:=gonality_temp[3];
                qbar_gonality_bounds:=Sprintf("{%o,%o}",gonality_temp[4][1],gonality_temp[4][2]);
                ram_data_elts:="\\N";
                reductions:="\\N";
                scalar_label:="\\N";
                torsion:="\\N";
                trace_hash:="\\N";
                traces:="\\N";
                fprintf filename, Sprintf("%o|%o|%o|%o|%o|%o|%o|%o|%o|%o|%o|%o|%o|%o|%o|%o|%o|%o|%o|%o|%o|%o|%o|%o|%o|%o|%o|%o|%o|%o|%o|%o|%o|%o|%o|%o|%o|%o|%o|%o|%o|%o|%o|%o|%o|%o|%o|%o|%o|%o|%o|%o|%o|%o|%o|%o|%o|%o|%o|%o|%o|%o|%o|%o|%o|%o|%o|%o|%o|%o|%o|%o\n",label,Glabel,all_degree1_points_known,autmuO_norms,bad_primes,base_genus,base_gerbiness,cm_discriminants,coarse_class,coarse_class_num,coarse_index,coarse_label,coarse_num,conductor,curve_label,deg_mu,dims,discB,discO,fine_label,fine_num,fuchsian_index,galEnd,generators,genus,genus_minus_rank,gerbiness,aut_gerbiness,has_obstruction,index,is_coarse,is_split,lattice_labels,lattice_x,level,level_is_squarefree,level_radical,level_is_prime,level_is_prime_power,log_conductor,models,mu_label,mults,name,newforms,nu2,nu3,nu4,nu6,num_bad_primes,num_known_degree1_noncm_points,num_known_degree1_points,obstructions,order_label,parents,parents_conj,pointless,power,psl2label,q_gonality,q_gonality_bounds,qbar_gonality,qbar_gonality_bounds,ram_data_elts,rank,reductions,scalar_label,simple,squarefree,torsion,trace_hash,traces);
            end for;
        end for;
    end for;
    return Sprint("Table produced :)");
end intrinsic;