# GAP 4.16.1, PrimGrp 4.0.3. All indices are catalogue indices at that degree.
if LoadPackage("primgrp") <> true then Error("PrimGrp is required"); fi;
degrees := [15,19,21,23,25,27,29,31,33,37,39,43,45,51];;
remaining := [];;
for n in degrees do
    affine := 0; absent := 0; proper := 0;
    for i in [1..NrPrimitiveGroups(n)] do
        g := PrimitiveGroup(n,i);
        if 2*Size(g) >= Factorial(n) then continue; fi;
        if IsElementaryAbelian(Socle(g)) then
            affine := affine+1;
            continue;
        fi;
        reps := List(Filtered(ConjugacyClasses(g), cls ->
            Order(Representative(cls))=2 and NrMovedPoints(Representative(cls))=n-1),
            Representative);
        if IsEmpty(reps) then
            absent := absent+1;
        elif Size(NormalClosure(g,Subgroup(g,reps))) < Size(g) then
            proper := proper+1;
        else
            Add(remaining,[n,i]);
        fi;
    od;
    Print(n," ",NrPrimitiveGroups(n)," ",affine," ",absent," ",proper,"\n");
od;
if remaining <> [[33,1]] then Error("unexpected residual group"); fi;
Print("Remaining proper nonaffine primitive group: ",remaining,"\n");
QUIT;
